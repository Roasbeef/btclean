import BtcLean.Impl.ISA.X86.EvalPubKeyDispatch

/-!
  # The public key verifier's x86-64 prologue

  Three saved registers and 144 local bytes precede the link.
  The digest and signature vector move to RBP and RBX. A fresh
  read of the thread guard fills the slot above the two objects.

  Checked claims:
  * The four stores reach the first key test and stay in the frame.
  * The guard comes from the entry TLS address.
-/

namespace BtcLean.Impl.ISA.X86.Eval.PubKey

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open VectorFrame (zeroAdd addZero)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {f : Flags} {r : Nat → Word}
  {base sp fs data obj pub vec digest : Word} {s t u : State} {n : Nat}

/-- The guard follows three saved register words in execution order. -/
def saves (m : Memory) (sp : Word) (r : Nat → Word) (guard : Word) : Memory :=
  let a := storeLE 8 m (sp + 160) (r 12)
  let b := storeLE 8 a (sp + 152) (r 5)
  let c := storeLE 8 b (sp + 144) (r 3)
  storeLE 8 c (sp + 136) guard

/-- The three pushes and guard store affect only the 168-byte frame. -/
theorem saves_frame (m : Memory) (sp : Word) (r : Nat → Word) (guard : Word) :
    Scan.Framed m (saves m sp r guard) sp 168 := by
  unfold saves
  iterate 4 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The verifier saves the incoming registers and the thread guard,
reserves 144 bytes and retains the key, digest and signature pointers. -/
theorem save (code : Mapped base coreAMD64PubKeyVerify m)
    (ex : UserSpan p.executable base coreAMD64PubKeyVerify.size)
    (top : r 4 = sp + 168) (write : UserSpan p.writable sp 168)
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 168 (fs + 40) 8) :
    CheckedArrives p ⟨base + 0, r, f, m, fs⟩ (fun t =>
      t.pc = base + 38 ∧ t.fsBase = fs ∧ t.mem = saves m sp r (readLE m (fs + 40) 8) ∧
      t.regs 4 = sp ∧ t.regs 3 = r 2 ∧ t.regs 5 = r 6 ∧ t.regs 7 = r 7 ∧
      t.regs 13 = r 13 ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 (r 12) (safe.storeField 160 8 (by decide))
  x86_block a
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 (r 5) (safe.storeField 152 8 (by decide))
  x86_block b
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (r 3) (safe.storeField 144 8 (by decide))
  x86_block c
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    zeroAdd, (apart.storeField 144 8 (by decide)).read_store,
    (apart.storeField 152 8 (by decide)).read_store,
    (apart.storeField 160 8 (by decide)).read_store]
  exact ⟨tls, Spend.xSlot write (by decide), (ex.2 38 (by decide +kernel)).1,
    _, .refl, rfl, rfl, rfl, BitVec.add_zero sp, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
