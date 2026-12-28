import SO3TransferOMA.Adapter

/-! Native readback for the unchanged adapter. The supplied statement has
a placeholder proof. Only its type is used by the adapter. -/

example : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) :=
  OMA.disproof

#print axioms SO3Transfer.Official.dataQ_inhabited
#print axioms SO3Transfer.Official.expanded_refutation
#print axioms OMA.disproof
