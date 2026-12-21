"""Replay against pinned LeftToSolve sources using Lean 4.36 and Mathlib."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
PIN = '62d8cbc9d65b44fb3462db99c977ea3d9ea20c8a'
BASE = f'https://raw.githubusercontent.com/lefttosolve2/open-math-agents/{PIN}/'
SOURCES = {
    'statements/wp-erdos-oler-conjecture.lean':
        '8d847d2281ca98bce6a2666fa658ae3277cece466832e07624a9a5c3e8ae3470',
    'reductions/wp-erdos-oler-conjecture.R1.lean':
        '081fd03fa31c8a2fecab4db163afd18fa473b7b191129678b2eb3338177ae510',
    'proofs/wp-erdos-oler-conjecture.R1.H1.lean':
        '15ff495037ad135cc56b005fa1b475fcb99db9369ef2472e9a4fc253c12e0f9b',
    'proofs/wp-erdos-oler-conjecture.R1.H2.lean':
        'd05681a2ec9536780a09feda0ceabda3203313a3d90d37d76419604cdb1c809e',
}


def fetch(path, checkout):
    if checkout:
        data = (checkout / path).read_bytes()
    else:
        with urlopen(BASE + path, timeout=60) as response:
            data = response.read()
    if sha256(data).hexdigest() != SOURCES[path]:
        raise ValueError('source hash mismatch for ' + path)
    return data.decode()


ROOT_AUDITS = ('OMA.twoCircle', 'OMA.R_wp_erdos_oler_conjecture_R1.finish_root',
               'root_from_vacancies', 'root_from_forest', 'root_from_spread_forest', 'root_from_motion', 'root_from_six_exceptions')


def conditional_unit(statement, reduction, two):
    """Use the pinned statement's type, not the declaration of the conjecture."""
    header = 'theorem main : '
    placeholder = 'type_of% @OMA.S_wp_erdos_oler_conjecture.main'
    target = statement.split(header, 1)[1].split(' := by', 1)[0]
    parent = reduction.split(header, 1)[1]
    if parent.count(placeholder) != 1 or two.count('theorem OMA.solution :') != 1:
        raise ValueError('unexpected declaration')
    parent = parent.replace(placeholder, target)
    two = two.split('import Mathlib', 1)[1].replace('theorem OMA.solution :', 'theorem OMA.twoCircle :')
    return f'''import MotionCases
import Approximation
import Oler
{two}
#print axioms OMA.twoCircle
namespace OMA.R_wp_erdos_oler_conjecture_R1
theorem finish_root : {parent}
#print axioms OMA.R_wp_erdos_oler_conjecture_R1.finish_root

open OMA.R_wp_erdos_oler_conjecture_R1_H3_R3.Extremal

theorem root_from_vacancies (h : ∀ k m, ¬ VacancyTest k m) : {target} :=
  OMA.R_wp_erdos_oler_conjecture_R1.finish_root OMA.solution OMA.twoCircle
    (reduce_to_vacancies h)
#print axioms root_from_vacancies

theorem root_from_forest (h : ∀ k m, ¬ ForestTest k m) : {target} :=
  OMA.R_wp_erdos_oler_conjecture_R1.finish_root OMA.solution OMA.twoCircle
    (reduce_to_forest h)
#print axioms root_from_forest

theorem root_from_spread_forest (h : ∀ k m, ¬ SpreadForestTest k m) : {target} :=
  OMA.R_wp_erdos_oler_conjecture_R1.finish_root OMA.solution OMA.twoCircle
    (reduce_to_spread_forest h)
#print axioms root_from_spread_forest

theorem root_from_motion (dense : ∀ k m, ¬ MotionCase false k m)
    (sparse : ∀ k m, ¬ MotionCase true k m) : {target} :=
  OMA.R_wp_erdos_oler_conjecture_R1.finish_root OMA.solution OMA.twoCircle
    (reduce_to_motion dense sparse)
#print axioms root_from_motion

theorem root_from_six_exceptions (h : SixExceptions) : {target} :=
  OMA.R_wp_erdos_oler_conjecture_R1.finish_root OMA.solution OMA.twoCircle
    (reduce_to_six_exceptions h)
#print axioms root_from_six_exceptions
'''


def audit_roots(log):
    for name in ROOT_AUDITS:
        audit = re.search("'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
        if not audit or {x.strip() for x in audit[1].split(',')} - {'propext','Classical.choice','Quot.sound'}:
            raise ValueError('missing or invalid audit for ' + name)


def replay(work, checkout):
    statement, reduction, oler, two = [fetch(p, checkout) for p in SOURCES]
    # Retain definitions only, before the conjecture declaration and before
    # the parent theorem whose type refers to the conjecture.
    s = 'OMAStatements/S_wp_erdos_oler_conjecture'
    r = 'OMAReductions/R_wp_erdos_oler_conjecture_R1'
    # Avoid expensive unification of the two integrals in Lean 4.36.
    before = '    congr 1\n    rw [intervalIntegral.integral_comp_sub_right'
    after = '    refine congrArg (fun z : ℝ => z * ‖w‖) ?_\n    rw [intervalIntegral.integral_comp_sub_right'
    if oler.count(before) != 1:
        raise ValueError('unexpected integral proof')
    oler = oler.replace(before, after)
    units = {
        s: statement.split('/-- The Erdős–Oler conjecture. -/')[0]
           + 'end OMA.S_wp_erdos_oler_conjecture\n',
        r: reduction.split('theorem main :')[0]
           + 'end OMA.R_wp_erdos_oler_conjecture_R1\n',
        'Oler': oler.replace('if_neg', 'ite_eq_right').replace('if_pos', 'ite_eq_left'),
        'Reduction': (ROOT / 'reductions/wp-erdos-oler-conjecture.R1.H3.R3.lean').read_text(),
    }
    for name in ['FiveCircles', 'OlerBridge', 'Remaining', 'ErdosOlerCore',
                 'DiskEdges', 'WallCorrection', 'WallBudget', 'CornerStrip', 'Rhombus', 'CentralArea',
                 'TriangleWeights', 'EarPair', 'CentralEars', 'DefectClassification',
                 'PolygonOler', 'RhombusOler', 'DelaunayBoundary',
                 'HexagonOler', 'ChainOler', 'FanPacking', 'EmptyCover',
                 'DiskMetricBridge', 'EarScalar', 'FanZigzag', 'Exterior',
                 'Vacancy', 'Triangulation', 'WallCounts', 'VacancyReduction',
                 'PatchWeights', 'HighDefect', 'DiskExtraction', 'PatchIndex', 'PanelPerm',
                 'WallRegion', 'WallCycle', 'MeshAssembly', 'HighGeometry', 'SixGeometry',
                 'PositiveGraph', 'PositiveMasks', 'PositiveShape', 'SixAssembly',
                 'FiveGeometry', 'FiveReduction', 'FiveCases', 'QuadCenters', 'FiveWitness',
                 'FivePentagon', 'RimFive', 'FiveAssembly', 'HighBound', 'ChainCount',
                 'MeshConnected', 'MeshFlow', 'RealizationReduction',
                 'CycleFill', 'CycleEuler', 'CycleInterior', 'CycleExterior',
                 'RimSites', 'CommonRings', 'FourGeometry', 'AfterFlip',
                 'FourPairs', 'FourPath', 'FourSquare', 'FourStar',
                 'HighRealized', 'FourReduction', 'PairPentagons',
                 'StripGeometry', 'StripBridge', 'ReducedRows', 'DoubleStrip',
                 'RootWords', 'SingleRoot',
                 'MeshExact', 'MeshTransport', 'MeshHeading', 'CutFlow', 'FlipDeficit', 'FlipAtlas',
                 'FlipPairing', 'BoundaryHeading', 'CutTranslation', 'CutAtlas', 'CutArea', 'CutFan', 'CutWalk', 'CutSpokes', 'RootPattern', 'RootClassification', 'PanelDevelopment',
                 'MeshPath', 'BankPotential', 'BankMass', 'BankRotation', 'LongChart', 'TiltOrientation', 'FlipTilt', 'ChainLift', 'TiltBound', 'PanelMesh', 'DevelopedPacking', 'DevelopedReduction',
                 'Extremal', 'ActiveRank', 'ExtremalBridge', 'WallDeficit', 'ContactAssembly',
                 'FrozenContacts', 'PackingLimit', 'Velocity', 'Tangent', 'LimitContacts', 'StaticLimit', 'Component', 'ContactDeveloped',
                 'Twenty',
                 'Radial',
                 'MarkedWalls',
                 'RadialSharp',
                 'TriVel',
                 'GridCount',
                 'LatticeMap',
                 'OffGrid',
                 'RadialLimit',
                 'Noncrystal',
                 'Propagation',
                 'WallLattice',
                 'LatticeCommon',
                 'Islands',
                 'ExternalRows',
                 'ThreeOff',
                 'IslandCount',
                 'Residual',
                 'VacantGrid',
                 'Cells',
                 'Tip',
                 'CellExtrema',
                 'SmallCells',
                 'GridNear',
                 'VacancyFaces',
                 'SixSites',
                 'CellCenter',
                 'OrientedCells',
                 'Seven',
                 'SevenCells',
                 'OpenDisk',
                 'SevenSites',
                 'FaceCore',
                 'Capacity',
                 'VacantCore',
                 'VacancyReductionFinal',
                 'UniformSeven',
                 'Approximation',
                 'FaceForest',
                 'CellForest',
                 'OccupiedForest',
                 'ForestLimit',
                 'CornerPair',
                 'DefectReserve',
                 'PanelHeight',
                 'MeshMass',
                 'MassShortfall',
                 'WallDescent',
                 'MixedAll',
                 'TwoSupports',
                 'MixedBanks',
                 'MixedRouting',
                 'ProperWindow',
                 'StripCount',
                 'LeastFailure',
                 'SiblingBridge',
                 'Apex',
                 'Mixed',
                 'SupportSpread',
                 'StripGap',
                 'TurnSupport',
                 'FoldWork',
                 'SpreadForest',
                 'Angular',
                 'MixedCount',
                 'MixedCut',
                 'MixedOrder',
                 'StripRigidity',
                 'DeepMass',
                 'DeepLimit',
                 'Torque',
                 'SixBounce',
                 'DirtyCover',
                 'CleanResidue',
                 'PinProjection',
                 'SparsePin',
                 'AxisBudget',
                 'AxisPin',
                 'GapSupport',
                 'Collapse',
                 'GapBarrier',
                 'NearestSlot',
                 'NearestCapacity',
                 'ContestedSeam',
                 'LocalPin',
                 'ReflectPin',
                 'Confinement',
                 'MotionCases',
                 'FoldCut']:
        units[name] = (ROOT / 'core' / (name + '.lean')).read_text()
    units['ConditionalRoot'] = conditional_unit(statement, reduction, two)
    env = dict(os.environ, LEAN_PATH=str(work) + os.pathsep + os.environ['LEAN_PATH'])
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name, src in units.items():
        print('Checking', name, flush=True)
        path = work / (name + '.lean')
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(src)
        p = subprocess.run(['lean', '-j2', '-DmaxHeartbeats=1000000', '-o', name + '.olean', name + '.lean'],
                           cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        print(p.stdout, end='', flush=True)
        p.check_returncode()
        if name == 'ConditionalRoot':
            audit_roots(p.stdout)
        if 'warning:' in p.stdout:
            raise ValueError('Lean warning in ' + name)
        for deps in re.findall(r'depends on axioms: \[([^\]]*)\]', p.stdout):
            if {a.strip() for a in deps.split(',')} - allowed:
                raise ValueError(deps)
        if name == 'RealizationReduction' and ".reduce_to_realizations' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for reduce_to_realizations')
        if name == 'StripBridge' and ".three_from_layouts' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for three_from_layouts')
        if name == 'DoubleStrip' and ".three_local' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for three_local')
        if name == 'SingleRoot' and ".single_root' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for single_root')
        if name == 'MeshExact' and ".fill_int' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for fill_int')
        if name == 'CutFlow' and ".orient_cut' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for orient_cut')
        if name == 'FlipAtlas' and ".triangle_three' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for triangle_three')
        if name == 'FlipPairing' and ".attached_area' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for attached_area')
        if name == 'BoundaryHeading' and ".rho_boundary' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for rho_boundary')
        if name == 'CutAtlas' and ".develop' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for develop')
        if name == 'RootClassification' and ".classify' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for classify')
        if name == 'PanelDevelopment' and ".rhombus_walk' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for rhombus_walk')
        if name == 'MeshPath' and ".simple_path' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for simple_path')
        if name == 'TiltBound' and ".tilted_lower' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for tilted_lower')
        if name == 'DevelopedPacking' and ".reflected_developed' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for reflected_developed')
        if name == 'DevelopedReduction' and ".reduce_to_developed' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for reduce_to_developed')
        checks = {'Extremal': 'Extremal.main', 'ActiveRank': 'Active.subset_count',
                  'ExtremalBridge': 'Extremal.reduce_to_contacts',
                  'WallDeficit': 'Normalized.deficit_bounds',
                  'ContactAssembly': 'Extremal.reduce_to_scales',
                  'FrozenContacts': 'Extremal.frozen_of_failure',
                  'PackingLimit': 'packing_limit',
                  'Velocity': 'velocity_limit',
                  'Tangent': 'tangent_contacts',
                  'LimitContacts': 'Extremal.Frozen.test',
                  'StaticLimit': 'Extremal.reduce_to_static',
                  'Component': 'Active.component_wall_count',
                  'ContactDeveloped': 'Extremal.reduce_to_critical_meshes',
                  'Twenty': 'twenty_projection_obstruction',
                  'Radial': 'Active.outward_depth',
                  'MarkedWalls': 'Extremal.thin_of_short',
                  'RadialSharp': 'Active.pinned_depth',
                  'TriVel': 'Extremal.TriVel.zero',
                  'GridCount': 'Extremal.one_vacancy',
                  'LatticeMap': 'Extremal.LimitTest.noGrid',
                  'OffGrid': 'Extremal.LimitTest.off_grid',
                  'RadialLimit': 'Extremal.Frozen.radial',
                  'Noncrystal': 'Extremal.LimitTest.noncrystal',
                  'Propagation': 'Extremal.lattice_third',
                  'WallLattice': 'Extremal.lattice_wall',
                  'LatticeCommon': 'Extremal.lattice_common',
                  'Islands': 'Extremal.LimitTest.corners',
                  'ExternalRows': 'Extremal.internal_count',
                  'ThreeOff': 'Extremal.two_core',
                  'IslandCount': 'Extremal.LimitTest.external',
                  'Residual': 'Extremal.reduce_to_defects',
                  'VacantGrid': 'Extremal.LimitTest.vacancy_bound',
                  'Cells': 'Extremal.cell_bound',
                  'Tip': 'Extremal.tip_unique',
                  'CellExtrema': 'Extremal.triple_tip',
                  'SmallCells': 'Extremal.small_cells',
                  'GridNear': 'Extremal.grid_face',
                  'VacancyFaces': 'Extremal.LimitTest.face_family',
                  'SixSites': 'Extremal.LimitTest.six_sites',
                  'CellCenter': 'Extremal.triple_center',
                  'OrientedCells': 'Extremal.oriented_center',
                  'Seven': 'Extremal.common_seven',
                  'SevenCells': 'Extremal.seven_cells',
                  'OpenDisk': 'Extremal.open_disk_five',
                  'SevenSites': 'Extremal.LimitTest.seven_sites',
                  'FaceCore': 'Extremal.prune_faces',
                  'Capacity': 'Extremal.LimitTest.face_capacity',
                  'VacantCore': 'Extremal.LimitTest.vacant_core',
                  'VacancyReductionFinal': 'Extremal.reduce_to_vacancies',
                  'UniformSeven': 'Extremal.uniform_seven_of_failure',
                  'Approximation': 'Extremal.reduce_to_six_exceptions',
                  'FaceForest': 'Extremal.FacePosition.adjacent',
                  'CellForest': 'Extremal.bridge_count',
                  'OccupiedForest': 'Extremal.occupied_forest',
                  'ForestLimit': 'Extremal.reduce_to_forest',
                  'CornerPair': 'Extremal.even_down_bound',
                  'DefectReserve': 'Walls.pair_reserve',
                  'PanelHeight': 'Circuit.height_mass',
                  'MeshMass': 'Normalized.reflected_mass',
                  'MassShortfall': 'Normalized.simultaneous_deficit',
                  'WallDescent': 'Normalized.Wall.pin_between',
                  'MixedAll': 'Developed.three_of_cuts',
                  'TwoSupports': 'Normalized.Wall.both_links',
                  'MixedBanks': 'Ray.read',
                  'MixedRouting': 'Developed.touch_of_routes',
                  'ProperWindow': 'Extremal.proper_window',
                  'StripCount': 'Extremal.coupled_strip_count',
                  'LeastFailure': 'Extremal.frozen_strips',
                  'SiblingBridge': 'h2_iff',
                  'Apex': 'Extremal.unit_share',
                  'Mixed': 'Extremal.mixed_leaf',
                  'SupportSpread': 'Extremal.Frozen.support_tangent',
                  'StripGap': 'Normalized.Wall.forced_gap',
                  'TurnSupport': 'Extremal.Frozen.turn_tangent',
                  'SpreadForest': 'Extremal.reduce_to_spread_forest',
                  'Angular': 'Extremal.angular_pair',
                  'MixedCount': 'Extremal.vacancy_three',
                  'MixedCut': 'Extremal.LimitTest.bridge_core',
                  'MixedOrder': 'Extremal.mixed_order',
                  'StripRigidity': 'Normalized.Wall.deep_mass',
                  'DeepMass': 'Normalized.deep_simultaneous_deficit',
                  'DeepLimit': 'Normalized.deep_limit',
                  'Torque': 'Extremal.AllSpreads.torque',
                  'SixBounce': 'Extremal.LimitTest.six_bounce',
                  'DirtyCover': 'Extremal.dirty_cover',
                  'CleanResidue': 'Extremal.clean_zero',
                  'PinProjection': 'Extremal.projection_pin',
                  'SparsePin': 'Extremal.LimitTest.sparse_pin',
                  'AxisBudget': 'Extremal.axis_budget',
                  'AxisPin': 'Extremal.LimitTest.forest_pin',
                  'GapSupport': 'Normalized.Wall.outward_high',
                  'Collapse': 'Extremal.Critical.collapse',
                  'GapBarrier': 'Normalized.Wall.gap_barrier',
                  'NearestSlot': 'Extremal.preferred_block',
                  'NearestCapacity': 'Extremal.preferred_capacity',
                  'ContestedSeam': 'Extremal.crowded_injective',
                  'LocalPin': 'Extremal.LimitTest.local_pin',
                  'ReflectPin': 'Extremal.LimitTest.reflect_pin',
                  'Confinement': 'Extremal.LimitTest.confined',
                  'MotionCases': 'Extremal.reduce_to_motion',
                  'FoldWork': 'Extremal.Frozen.inward',
                  'FoldCut': 'Extremal.FoldBound.escape'}
        if name in checks and f".{checks[name]}' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for ' + checks[name])
        if name == 'Remaining' and '.remaining\' depends on axioms:' not in p.stdout:
            raise ValueError('missing audit for remaining')
        if name == 'VacancyReduction' and ".reduce_to_assemblies' depends on axioms:" not in p.stdout:
            raise ValueError('missing audit for reduce_to_assemblies')


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--checkout', type=Path, help='local open-math-agents checkout')
    args = parser.parse_args()
    if 'version 4.36.0,' not in subprocess.check_output(['lean', '--version'], text=True):
        raise SystemExit('Expected Lean 4.36.0')
    with tempfile.TemporaryDirectory() as build:
        replay(Path(build), args.checkout)
