module

public import Qatlib.Concepts.DiscreteCalc.CommutingDiff.DiscreteVectorCalculus
public import Qatlib.Foundations.FiniteCertCore.ErrorBounds.FiniteErrorBounds
public import Qatlib.Foundations.FiniteCertCore.SignedMarginal.FiniteMarginal
public import Qatlib.Foundations.FiniteCertCore.EnergyBounds.IntegerEnergyBounds
public import Qatlib.Foundations.FiniteCertCore.PolyWindow.RationalPolynomial
public import QuantumScientificComputing.EllipticExceedance.EllipticCutRound3
public import QuantumScientificComputing.GoalAfemQuantumSourceDiscovery.AfemFloor
public import QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation.MortarCoupledAssembly
public import QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation.MortarTraceInverseRound3
public import QuantumScientificComputing.VlasovFeedbackQuantumPropagation.PathWindow
public import QuantumScientificComputing.VlasovFeedbackQuantumPropagation.Round3
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-! Axiom whitelist for the adopted QCFD finite certificates. -/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

theorem qcfd_retained_div_curl {V : Type} (x y z : V → V) (a b c : V → Int)
    (hxy : ∀ i, y (x i) = x (y i)) (hxz : ∀ i, z (x i) = x (z i))
    (hyz : ∀ i, z (y i) = y (z i)) (i : V) :
    Qatlib.Concepts.DiscreteCalc.CommutingDiff.div x y z
      (Qatlib.Concepts.DiscreteCalc.CommutingDiff.curl x y z a b c) i = 0 :=
  Qatlib.Concepts.DiscreteCalc.CommutingDiff.div_curl x y z a b c hxy hxz hyz i

run_cmd do
  for target in #[
    ``Qatlib.Concepts.DiscreteCalc.CommutingDiff.diff,
    ``Qatlib.Concepts.DiscreteCalc.CommutingDiff.curl,
    ``Qatlib.Concepts.DiscreteCalc.CommutingDiff.div,
    ``Qatlib.Concepts.DiscreteCalc.CommutingDiff.div_curl,
    ``Qatlib.Foundations.FiniteCertCore.EnergyBounds.high_spectral_mass,
    ``Qatlib.Foundations.FiniteCertCore.EnergyBounds.local_le_assembled,
    ``Qatlib.Foundations.FiniteCertCore.EnergyBounds.gather_majorant,
    ``Qatlib.Foundations.FiniteCertCore.EnergyBounds.trace_assembly,
    ``Qatlib.Foundations.FiniteCertCore.SignedMarginal.marginal,
    ``Qatlib.Foundations.FiniteCertCore.SignedMarginal.marginal_mul,
    ``Qatlib.Foundations.FiniteCertCore.SignedMarginal.marginal_add,
    ``Qatlib.Foundations.FiniteCertCore.SignedMarginal.marginal_swap,
    ``Qatlib.Foundations.FiniteCertCore.SignedMarginal.marginal_step,
    ``Qatlib.Foundations.FiniteCertCore.PolyWindow.mulLinear,
    ``Qatlib.Foundations.FiniteCertCore.PolyWindow.windowIntegral,
    ``Qatlib.Foundations.FiniteCertCore.ErrorBounds.affine_recurrence_le,
    ``Qatlib.Foundations.FiniteCertCore.ErrorBounds.difference_error_le,
    ``Qatlib.Foundations.FiniteCertCore.ErrorBounds.weighted_interval,
    ``QuantumScientificComputing.EllipticExceedance.Round3.cutThreshold,
    ``QuantumScientificComputing.EllipticExceedance.Round3.countGap,
    ``QuantumScientificComputing.MortarPenaltyRobustQuantumCondensation.inverse_intervals_separated,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.scaledPath,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.path_integral_exact,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.path_integral_lower,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.vlasov_steps,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.vlasov_mask_interval,
    ``QuantumScientificComputing.VlasovFeedbackQuantumPropagation.vlasov_kick_remainder,
    ``QuantumScientificComputing.GoalAfemQuantumSourceDiscovery.mass_floor_for_product,
    ``QuantumScientificComputing.GoalAfemQuantumSourceDiscovery.afem_local_dual] do
    let axioms ← Lean.collectAxioms target
    for axiomName in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{target} depends on {axiomName}"
    Lean.logInfo m!"{target} depends on {axioms}"
