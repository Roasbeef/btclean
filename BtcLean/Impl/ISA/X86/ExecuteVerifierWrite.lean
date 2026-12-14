import BtcLean.Impl.ISA.X86.ExecuteVerifierPrepare

/-!
  # Writing the key and receiver on x86-64

  Checked claims:
  * After the selected clear the first four stores write the receiver
    and the three saved key words. Later argument slots remain intact.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp vm fs main ptr len capacity : Word} {d : Nat}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

variable {heap : Memory} {site addr : Word} {bytes : Array (BitVec 8)}

/-- A write inside the lower 192 bytes leaves the next checked block
mapped. The higher argument slots stay outside this interval. -/
theorem afterField {post : State → Prop} (code : Mapped site bytes m)
    (safe : DisjointRead sp 192 site bytes.size) (frame : Framed m heap sp 192)
    (next : Mapped site bytes heap → Framed m heap sp 192 →
      CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  next (frame.mapped safe code) frame

/-- Advance the pinned block after one verified result-field store. -/
scoped macro "x86_result_field " code:ident safe:ident : tactic =>
  `(tactic|
    (apply afterField $code $safe
     · apply Framed.write (by decide)
       assumption
     intro next held
     x86_block next))

private theorem overwrite (r : Nat → Word) (a b : Word) :
    put (put r 1 a) 1 b = put r 1 b := by
  funext i
  by_cases eq : i = 1 <;> simp [put_apply, eq]

/-- The result starts with the VM followed at offset 56 by the key header. -/
def keyFields (m : Memory) (sp vm : Word) : Memory :=
  let a := storeLE 8 m (sp + 80) vm
  let b := storeLE 8 a (sp + 136) (readLE m (sp + 192) 8)
  let c := storeLE 8 b (sp + 144) (readLE m (sp + 200) 8)
  storeLE 8 c (sp + 152) (readLE m (sp + 208) 8)

/-- All three key words are read from their live argument slots and
stored in the verifier record beside the receiver. -/
theorem writeKeyFields
    (code : Mapped btcdAMD64ParseBaseSigVerifierBase btcdAMD64ParseBaseSigVerifier m)
    (ex : UserSpan p.executable btcdAMD64ParseBaseSigVerifierBase
      btcdAMD64ParseBaseSigVerifier.size)
    (top : r 4 = sp + 8) (read : UserSpan p.readable sp 248)
    (write : UserSpan p.writable sp 192) :
    CheckedArrives p ⟨btcdAMD64ParseBaseSigVerifierBase + 291, r, f, m, fs⟩ (fun t =>
      t.pc = btcdAMD64ParseBaseSigVerifierBase + 344 ∧ t.fsBase = fs ∧
      t.mem = keyFields m sp (r 1) ∧
      t.regs = put r 1 (readLE m (sp + 208) 8)) := by
  have safe := missesText write ex
  have initial : Framed m m sp 192 := fun _ _ _ => rfl
  x86_block code
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  iterate 2
    x86_result_field code safe
    simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
    refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide), ?_⟩
  x86_result_field code safe
  simp only [zeroAdd, top, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨Spend.xSlot read (by decide), Spend.xSlot write (by decide),
    by dsimp only; decide, _, .refl, rfl, rfl, ?_⟩
  simp (disch := exact DisjointRead.atOffsets sp (by decide)) only
    [keyFields, DisjointRead.read_store, overwrite]
  exact ⟨rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Execute
