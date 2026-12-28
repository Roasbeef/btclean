import BtcLean.Impl.ISA.X86.BtcdDecode.TxSite
import BtcLean.Impl.ISA.X86.Chain.Go.PoolCall

/-!
  # The return address in the transaction reader of btcd on x86-64

  On this machine the return address is on the stack. A call of the function
  must leave it as it is, so the ranges of the pool do not contain it.

  Checked claims: `TxSite.linked` adds the return address to the ranges that
  calls leave alone.
-/

namespace BtcLean.Impl.ISA.X86.BtcdDecode

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.RV64.Go (Activation Given Now Pool)
open BtcLean.Impl.ISA.X86.Go Wide

variable {G : Program} {S : Given} {pool r : Nat → Word} {start m₀ m : Memory}
  {ws old w l l' new hs : List (Word × Nat)} {sp : Word} {depth cost k : Nat}

/-- A function that the transaction reader calls can leave the return address
alone. -/
theorem TxSite.linked (site : TxSite G S pool r start ws old)
    (now : Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w l new k m)
    (held : Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp l hs m) (under : sp.toNat ≤ (r 4).toNat) :
    Now G.base S ⟨r 4, ws, cost, m₀⟩ sp depth w ((r 4, 8) :: l) new k m ∧
      Pool G.base S ⟨r 4, ws, cost, m₀⟩ sp ((r 4, 8) :: l) hs m := by
  have bounds : ∀ x, Hits (r 4, 8) x → G.heap.floor ≤ x.toNat ∧ x.toNat < G.top := by
    intro x hit
    have low : G.heap.floor + (txDepth G + 496) ≤ (r 4).toNat := site.ready.stack.low
    have high := site.ready.high
    have top := G.top_le
    have inner : (x - r 4).toNat < 8 := hit
    have := (r 4).isLt
    rw [BitVec.toNat_sub] at inner
    omega
  have live : ∀ x, Hits (r 4, 8) x → G.base.heap.live m₀ x := fun x hit =>
    now.first.stack x (bounds x hit).1 (bounds x hit).2
  refine ⟨now.hold fun x hit => ?_, ?_⟩
  · have safe := site.ready.linked.deeper under x hit
    exact ⟨now.live x (live x hit), safe.user, safe.high⟩
  · refine (held.more (qs := [(r 4, 8)]) fun q mem t one x hit other => ?_).less fun t one =>
      ⟨t, ?_, Part.refl⟩
    · obtain rfl := List.mem_singleton.mp one
      have safe := site.ready.linked x other
      exact held.mine q mem x hit ⟨live x other, safe.user, safe.high⟩ (site.clear x other)
    · rcases List.mem_cons.mp one with rfl | one
      · exact List.mem_append_right _ (.head _)
      · exact List.mem_append_left _ one

end BtcLean.Impl.ISA.X86.BtcdDecode
