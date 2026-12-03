import MajdaLi
import Lean

/-! Follow type and proof terms of project declarations in the loaded kernel environment.
Library implementation nodes outside MajdaLi are excluded. Positive controls ensure
the traversal actually sees proof bodies. This is supplementary to the independent audit. -/

open Lean Elab Command

private def isProject (n : Name) : Bool :=
  n.toString.contains "MajdaLi"

private partial def projectClosure (env : Environment) (todo : List Name)
    (seen : NameSet := {}) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n || !isProject n then projectClosure env rest seen else
    let children := match env.checked.get.find? n with
      | some ci => ci.getUsedConstantsAsSet.toList
      | none => []
    projectClosure env (children ++ rest) (seen.insert n)

elab "#check_path " root:ident " contains " hit:ident : command => do
  let s := projectClosure (← getEnv) [root.getId]
  unless s.contains hit.getId do throwError "Missing required proof dependency {hit.getId} in {root.getId}"
  logInfo m!"PRESENT {root.getId} -> {hit.getId}"

elab "#check_path " root:ident " excludes " hit:ident : command => do
  let s := projectClosure (← getEnv) [root.getId]
  if s.contains hit.getId then throwError "Unexpected proof dependency {hit.getId} in {root.getId}"
  logInfo m!"ABSENT {root.getId} -> {hit.getId}"

#check_path MajdaLi.Proofs.PaperRoute.theorem31_from_local contains MajdaLi.Proofs.PaperRoute.past_window
#check_path MajdaLi.Proofs.PaperRoute.theorem31_from_local contains MajdaLi.Proofs.SobolevContinuation.cannot_stop_by_S
#check_path MajdaLi.Proofs.PaperRoute.theorem31_from_local contains MajdaLi.Proofs.PaperRoute.bootstrapWindow
#check_path MajdaLi.Proofs.PaperRoute.theorem31_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path MajdaLi.Proofs.PaperRoute.theorem31_from_local excludes MajdaLi.PaperFrozen.concrete_solution


#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.PaperRoute.past_window
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.OriginalBootstrap.packet_tracking
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.OriginalBootstrap.input_running
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.IntegratingFactor.R63
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.IntegratingFactor.weighted_source
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.PacketInitial.physical_initial
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Compatibility.augmented_of_physical
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Resonance.residual_identity
#check_path MajdaLi.Proofs.printed_theorem31_from_local excludes MajdaLi.Tracking.tracking_bounds
#check_path MajdaLi.Proofs.printed_theorem31_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path MajdaLi.Proofs.printed_theorem31_from_local excludes MajdaLi.FinalConstruction.exact_singlePackets_of_envelopes
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.PaperCompact.exact_gradient_identity
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Scales.centerLower_monotone_and_sup
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.PaperRoute.OriginalSupport.support_of_physical
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.PaperRoute.OriginalSupport.R73
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.PaperRoute.OriginalSupport.duhamel
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.Proofs.PaperRoute.zero_of_integral_gronwall
#check_path MajdaLi.Proofs.printed_theorem31_from_local excludes MajdaLi.Cone.gradient_zero_outside
#check_path MajdaLi.Proofs.li_estimate_false_from_local contains MajdaLi.Proofs.ConeEnergy.lemma25
#check_path MajdaLi.Proofs.li_estimate_false_from_local contains MajdaLi.Proofs.compactMaximumForLi
#check_path MajdaLi.Proofs.li_estimate_false_from_local excludes MajdaLi.Drivers.exists_cutEvolution
#check_path MajdaLi.Proofs.PaperRoute.invoke_quoted69 contains MajdaLi.Proofs.PaperRoute.quoted69_hypotheses
#check_path MajdaLi.Proofs.PaperRoute.invoke_quoted69 excludes MajdaLi.Drivers.exists_cutEvolution
#check_path MajdaLi.Proofs.PaperRoute.higher_level_reaches_window contains MajdaLi.Proofs.PaperRoute.lower_order_on
#check_path MajdaLi.Proofs.PaperRoute.higher_level_reaches_window excludes MajdaLi.Proofs.ConeEnergy.physical_unique
#check_path MajdaLi.Proofs.PaperRoute.selected_smooth_of_higher_local contains MajdaLi.Proofs.PaperRoute.higher_level_reaches_window
#check_path MajdaLi.Proofs.Higher.smooth_gluing contains MajdaLi.TracedCones.relative_sum_cases
#check_path MajdaLi.Proofs.printed_theorem31_from_local contains MajdaLi.TracedCones.relative_sum_cases
#check_path MajdaLi.Proofs.PaperRoute.sp1_finite_from_quote contains MajdaLi.Proofs.PaperRoute.contained_continuation_from_quote
#check_path MajdaLi.Proofs.PaperRoute.sp1_finite_from_quote contains MajdaLi.Proofs.SobolevContinuation.uniform_of_energy_ineq
#check_path MajdaLi.Proofs.PaperRoute.packet_SP1_to_SP7 contains MajdaLi.Proofs.PaperRoute.errorRate_at_threshold
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.theorem69_from_standard_results
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.short_time_in_compact
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.continuation_by_restart
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.compact_quadratic_bounds
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.energy_comparison_of_bounds
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.energy_inequality_from_tools
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.energy_identity_on_slab
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.regularized_sobolev_jet
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.difference_kernel_bound_from_young
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.compact_symmetrizer_bounds
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.tame_forcing_on_lifetime
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.SobolevMollifier.energy_identity_by_mollification
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.invoke_quoted69
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.localInput_from_quoted69
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.energy_bounds_from_quote
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.OriginalSupport.R73
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.Proofs.PaperRoute.packedFromLocal
#check_path MajdaLi.Proofs.printed_theorem31_from_citations contains MajdaLi.TracedCones.relative_sum_cases
#check_path MajdaLi.Proofs.printed_theorem31_from_citations excludes MajdaLi.Drivers.exists_cutEvolution
#check_path MajdaLi.Proofs.printed_theorem31_from_citations excludes MajdaLi.Cone.gradient_zero_outside
#check_path MajdaLi.Proofs.printed_theorem31_from_citations excludes MajdaLi.FinalConstruction.exact_singlePackets_of_envelopes
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.PaperRoute.packedFromLocal
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.PaperRoute.higher_level_reaches_window
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.PaperRoute.h3_uniqueness_for_packet
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.ConeEnergy.physical_unique_via_lemma25
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.PaperRoute.joint_smooth_from_spatial_time
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations contains MajdaLi.Proofs.Higher.smooth_gluing
#check_path MajdaLi.Proofs.PaperRoute.packed_regularities_from_citations excludes MajdaLi.Proofs.PaperRoute.second_of_selected_local_packets
#check_path MajdaLi.Proofs.li_estimate_false_from_citations contains MajdaLi.Proofs.PaperRoute.assemblyPacket
