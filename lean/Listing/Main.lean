import Listing.Endpoints
/- SPDX-License-Identifier: MIT
   Acceptance against the independent specifications. -/
set_option autoImplicit false
namespace Listing

theorem accepted : Claim := generic
theorem acceptedBits : BitClaim := bitResult
theorem acceptedTrade : TradeClaim := trade
theorem acceptedLinear : LinearClaim := linear

#print axioms accepted
#print axioms acceptedBits
#print axioms acceptedTrade
#print axioms acceptedLinear
#print axioms mix_bound
#print axioms last_pass
#print axioms grid_bounds
#print axioms hierarchy
#print axioms slots
#print axioms Source.lifted
#print axioms rootBound

end Listing
