import BtcLean.Impl.ISA.X86.EvalPubKeyDer

/-!
  # The x86-64 lax DER parser prologue

  The routine saves four registers and its thread guard. It also
  reads the same context slot as the caller and clears XMM0 before
  constructing the compact initialization input.

  Checked claims:
  * The signature byte count survives in RBX.
  * The context, output pointer, zero vector and saved stack words
    are available before the four aligned stores.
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

/-- The DER parser pushes four registers and stores the guard at +72. -/
def derSaves (m : Memory) (sp : Word) (r : Nat → Word) (guard : Word) : Memory :=
  let a := storeLE 8 m (sp + 112) (r 13)
  let b := storeLE 8 a (sp + 104) (r 12)
  let c := storeLE 8 b (sp + 96) (r 5)
  let d := storeLE 8 c (sp + 88) (r 3)
  storeLE 8 d (sp + 72) guard

/-- The saved words all lie in the parser's 120-byte frame. -/
theorem derSaves_frame (m : Memory) (sp : Word) (r : Nat → Word) (guard : Word) :
    Scan.Framed m (derSaves m sp r guard) sp 120 := by
  unfold derSaves
  iterate 5 apply Scan.Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The linked DER parser saves its caller, retains the signature
length and sets up the context, output and zero vector. -/
theorem saveDer (code : Mapped coreAMD64ParseDerLaxBase coreAMD64ParseDerLax m)
    (ex : UserSpan p.executable coreAMD64ParseDerLaxBase coreAMD64ParseDerLax.size)
    (top : r 4 = sp + 120) (write : UserSpan p.writable sp 120)
    (tls : UserSpan p.readable (fs + 40) 8) (apart : DisjointRead sp 120 (fs + 40) 8)
    (read : UserSpan p.readable coreAMD64SecpContextSlotBase 8)
    (slot : readLE m coreAMD64SecpContextSlotBase 8 = coreAMD64SecpContextBase)
    (away : DisjointRead sp 120 coreAMD64SecpContextSlotBase 8) :
    CheckedArrives p ⟨coreAMD64ParseDerLaxBase + 0, r, f, m, fs⟩ (fun t =>
      t.pc = coreAMD64ParseDerLaxBase + 56 ∧ t.fsBase = fs ∧
      t.mem = derSaves m sp r (readLE m (fs + 40) 8) ∧ t.regs 4 = sp ∧
      t.regs 3 = r 2 ∧ t.regs 6 = r 7 ∧ t.regs 7 = coreAMD64SecpContextBase ∧
      t.regs 13 = sp ∧ t.regs 14 = r 14 ∧ t.regs 15 = r 15 ∧
      t.regs 16 = 0 ∧ t.regs 17 = 0 ∧
      t.regs 5 = r 6 ∧ t.regs 12 = r 7) := by
  have safe := Payload.textAway write ex
  x86_block code
  simp only [top, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have a := code.afterStore 8 (r 13) (safe.storeField 112 8 (by decide))
  x86_block a
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have b := a.afterStore 8 (r 12) (safe.storeField 104 8 (by decide))
  x86_block b
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have c := b.afterStore 8 (r 5) (safe.storeField 96 8 (by decide))
  x86_block c
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  have d := c.afterStore 8 (r 3) (safe.storeField 88 8 (by decide))
  change DisjointRead sp 120 (coreAMD64ParseDerLaxBase + 7981280#64) 8 at away
  x86_block d
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.reduceNeg, BitVec.reduceAdd,
    zeroAdd, (apart.storeField 88 8 (by decide)).read_store,
    (apart.storeField 96 8 (by decide)).read_store,
    (apart.storeField 104 8 (by decide)).read_store,
    (apart.storeField 112 8 (by decide)).read_store,
    (away.storeField 88 8 (by decide)).read_store,
    (away.storeField 96 8 (by decide)).read_store,
    (away.storeField 104 8 (by decide)).read_store,
    (away.storeField 112 8 (by decide)).read_store]
  refine ⟨read, tls, Spend.xSlot write (by decide), ?_⟩
  have e := d.afterStore 8 (readLE m (fs + 40) 8) (safe.storeField 72 8 (by decide))
  x86_block e 56
  exact ⟨(ex.2 56 (by decide +kernel)).1, _, .refl, rfl, rfl, rfl, rfl,
    rfl, rfl, slot, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Eval.PubKey
