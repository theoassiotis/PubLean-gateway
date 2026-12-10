module

public import LeanGateway.ForwardResults
public import LeanGateway.GatewayReverse

@[expose] public section

namespace LeanGateway

/-- Theorem 1.4, both critical intertwinings on the closed chambers. -/
theorem theorem14 : Theorem14 := by
  intro n β _ hβ t
  exact ⟨nonstationary_forward_gateway n hβ t, reverse_gateway n hβ t⟩

end LeanGateway
