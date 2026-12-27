import BtcLean.Impl.ISA.X86.Parse.ItemData
import BtcLean.Impl.ISA.X86.Parse.ItemStart

/-!
  # One round of Core's witness loop on x86-64

  Checked claims:
  * `itemRound`: the code appends one item and reads it, or throws if the
    decoder refuses it.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Parse (PairAt StreamAt Room scriptRoom)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs kind v l a b h e d f :
  Word} {size goal n len : Nat} {rest : List UInt8} {heap : Memory} {r u : Nat → Word} {g : Flags}

/-- One round of the loop. -/
theorem itemRound (env : ParseHost p lib H fs kind v heap)
    (site : ReaderSite p r l a b h size 4824 4832 24)
    (spot : RowSpot H r a b h size 4824 4832 24 e heap)
    (stackTaken : H.Owned heap (r 4 - 4824#64) 4832) (headerTaken : H.Owned heap h 24)
    (feed : StreamAt (user p) H a b size rest heap) (pair : PairAt (user p) H (r 7) a heap)
    (stop : readLE heap (h + 16#64) 8 = f) (more : f ≠ e)
    (left : Room H heap scriptRoom) (slots : ItemSlots r h e goal n heap)
    (start : d + BitVec.ofNat 64 (24 * len) = e) (small : 24 * (len + 1) < 2 ^ 63)
    (word : goal < 2 ^ 64) (begin_ : readLE heap h 8 = d) (u4 : u 4 = r 4 - 312#64)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64ReadTxBase + 1328#64, u, g, heap, fs⟩
      (ItemDone p lib H fs kind v r a b h e size goal n len rest heap) := by
  refine (itemStart env site spot stackTaken headerTaken feed pair stop more left slots u4 df).bind
    fun t done => ?_
  obtain ⟨pc, u1, g1, m1, fs1⟩ := t
  rcases done with ⟨x, tail, found, limit, at_, tls, mid, blank, u0⟩ | wrong
  swap
  · exact .done (.inr wrong)
  dsimp only at at_ tls mid blank u0
  subst at_ tls
  refine (itemGrow site spot stackTaken headerTaken left found limit start small word begin_ mid
    blank u0).bind fun t done => ?_
  rcases done with done | ⟨d', k, at_, tls, opened⟩
  · exact .done done
  obtain ⟨pc, u2, g2, m2, fs2⟩ := t
  dsimp only at at_ tls opened
  subst at_ tls
  exact itemData site spot stackTaken headerTaken feed pair left found limit start small word
    begin_ opened

end BtcLean.Impl.ISA.X86.Parse
