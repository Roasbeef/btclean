import BtcLean.Impl.ISA.RV64.ExecuteShaEnter

/-!
  # Clearing the RV64 Hash160 caller's return area

  The linked function initializes its result with individual byte
  stores. Each block starts in the memory written by the previous one.

  Checked claims:
  * The checked stores cover exactly twenty consecutive byte offsets.
  * Reads disjoint from that range retain their previous values.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp : Word}

/-- The first n stores clear consecutive bytes starting at the given address. -/
def shaClearBytes (m : Memory) (a : Word) : Nat → Memory
  | 0 => m
  | n + 1 => storeLE 1 (shaClearBytes m a n) (a + word n) 0

/-- The clear leaves the helper's other saved words intact. -/
theorem shaClearBytes_framed (m : Memory) (a : Word) (n : Nat) (fit : n ≤ 20) :
    Framed m (shaClearBytes m a n) a 20 := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    apply Framed.write _ (ih (by omega))
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact fit

private theorem afterByte {off pc : Word} {post : State → Prop}
    (image : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (safe : DisjointRead sp 296 btcdRV64Hash160Base btcdRV64Hash160.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (fits : off.toNat + 1 ≤ 296)
    (next : Mapped btcdRV64Hash160Base btcdRV64Hash160 (storeLE 1 m (sp + off) 0) →
      CheckedArrives p ⟨pc, r, storeLE 1 m (sp + off) 0⟩ post) :
    DataAccess p.writable (sp + off) 1 ∧
      CheckedArrives p ⟨pc, r, storeLE 1 m (sp + off) 0⟩ post :=
  ⟨Spend.rvSlot write aligned fits (by decide) (Nat.mod_one _),
    next (image.afterStore 1 0 (by
      have gap := safe.storeField off.toNat 1 fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩

/-- The return area is cleared before the call to SHA-256. Only the
twenty bytes addressed by the unrolled stores change. -/
theorem shaClear (mapped : Mapped btcdRV64Hash160Base btcdRV64Hash160 m)
    (ex : TextAccess p btcdRV64Hash160Base btcdRV64Hash160.size)
    (safe : DisjointRead sp 296 btcdRV64Hash160Base btcdRV64Hash160.size)
    (write : Span p.writable sp 296) (aligned : sp.toNat % 8 = 0)
    (area : r 5 = sp + 144) :
    CheckedArrives p ⟨btcdRV64Hash160Base + 44, r, m⟩ (fun t =>
      t.pc = btcdRV64Hash160Base + 124 ∧ t.regs = r ∧ t.mem = shaClearBytes m (sp + 144) 20) := by
  iterate 20
    rv_block mapped
    simp only [area, BitVec.add_assoc, BitVec.reduceAdd]
    apply afterByte mapped safe write aligned (by decide)
    intro mapped
  refine ⟨_, .refl, rfl, rfl, ?_⟩
  simp [shaClearBytes, word, BitVec.add_assoc]

end BtcLean.Impl.ISA.RV64.Execute
