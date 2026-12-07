import RowScaling
import SumResidual
import MaskSystem

/-! Kernel axiom receipt for the exact residual and flow soundness modules. -/

#print axioms ElectricalFlow.ExactCertificate.scaled_positive_residual
#print axioms ElectricalFlow.ExactCertificate.total_positive_residual
#print axioms ElectricalFlow.ExactCertificate.positive_exact_factors
#print axioms ElectricalFlow.Bipartite.of_positive_column_budget
#print axioms ElectricalFlow.Bipartite.extract_coarse_potential
#print axioms ElectricalFlow.Scaling.encoded_mean
#print axioms ElectricalFlow.Scaling.encoded_factor_lower
#print axioms ElectricalFlow.Interval.factor_lower
#print axioms ElectricalFlow.Interval.ediv_enclosure
#print axioms ElectricalFlow.Interval.residual_upper
#print axioms ElectricalFlow.SupportExtension.extend
#print axioms ElectricalFlow.SupportExtension.pullback
#print axioms ElectricalFlow.SupportExtension.supported_iff_mask_system
#print axioms ElectricalFlow.SupportExtension.native_of_mask_system
