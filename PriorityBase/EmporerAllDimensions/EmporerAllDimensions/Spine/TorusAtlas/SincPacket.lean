import EmporerAllDimensions.Spine.TorusAtlas.Field
import EmporerAllDimensions.Spine.BX01

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.TorusTwo.Atlas

/-- Sample the cardinal packet at the fixed two-dimensional residual point. -/
def sincPacket (c : Counts) : Modes :=
  fun j =>
    let w := BX01.packet (freq j) (fun i => if i = 0 then 3 / 8 else -1 / 4)
    (w : ℂ) * baseModes c j

theorem sincPacket_endpoint (d : ℕ) (hd : 2 ≤ d) (c : Counts) :
    Realized d hd (sincPacket c) :=
  realize d hd (sincPacket c)

#print axioms sincPacket_endpoint

end EmporerAllDimensions.TorusTwo.Atlas
end
