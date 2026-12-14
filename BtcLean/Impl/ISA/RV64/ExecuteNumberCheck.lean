import BtcLean.Impl.ISA.RV64.ExecuteNumberFirst

/-!
  # RV64 loop entry after the first positive operand

  The positive push consumes one byte without charging a counted
  operation. Its allocation must leave the tokenizer, plain engine
  fields and the caller's slots intact.

  Checked claims:
  * The linked stack depth check reaches the index update with the
    cursor at one, ordinal zero and operation count zero.
  * The single item still holds the fresh number and its payload.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32 publishOne advanceCursor)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory}
  {count : Nat} {tail : List UInt8}

/-- The pointer and stored opcode ordinal after the first width-one
token come from the initial tokenizer and the ordinal increment. -/
theorem firstOrdinalAt (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) (ra : Word) (op : UInt8) :
    let out := opcodeMemory s.mem (base old) vm ra op
    readLE out (vm + 176) 8 = r 10 ∧ (readLE out (vm + 208) 4).truncate 32 = 0 := by
  have slot := (separate clear).2.field 176 8 (by decide)
  have ptr := (freshAtNext h clear ra).1
  simp (disch := decide) only [opcodeMemory, afterNext, oneMemory, publishOne, advanceCursor,
    store64, BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofNat_eq_ofNat, DisjointRead.read_field]
  exact ⟨(slot.read_store _ _).trans ptr, (readLE_store32 ..).trans rfl⟩

/-- After the first OP_1 through OP_16, the linked depth check
reaches the shared index update with the tokenizer cursor at one
and a main stack containing the allocated byte. -/
theorem AfterPositive.checked
    (req : AfterPositive p live protect m s.mem old vm main ra (r 27) buf op n t)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) (op :: tail))
    (regions : NumberLive live protect old vm main) (frame : NumberStack p live old vm main)
    (clear : Clear old vm 440) (item : Clear old main 24)
    (size : r 11 = word (op :: tail).length) :
    ∃ u, CheckedTrace p t u ∧ u.mem = t.mem ∧
      SingletonChecked live m old vm main ra buf 1 9 (r 27) (r 10) (op :: tail) 0 u := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, nil, _, result, header, slice, _, kept⟩ := req
  dsimp only at addr top thread nil result header slice kept ⊢
  subst pc
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE out (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  have saved := result.saved regions clear item
  obtain ⟨plain, idx, alt, depth⟩ := result.counts regions h clear frame
  have fields : readLE out (vm + 312) 1 = 0 ∧ readLE out (vm + 376) 8 = 0 := by
    simp (disch := decide) only [result.original regions h clear frame, completed,
      txCopy, List.foldl_cons, List.foldl_nil, tokenModel, tokenizer, tokenFields, stacksModel,
      mainModel, stackStores, scriptsModel, assigned, ite_true, eq_self, NewEngine.fields,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, DisjointRead.read_field]
    simp [readLE]
  obtain ⟨u, run, ready, stack, g, receiver, same⟩ :=
    stackLimit method.1 method.2.1 (region layout.read env.read)
      (aligned layout.read layout.aligned) data.engine.1.2.1 data.engine.2.2.1
      top nil saved.2.2.1 one alt
  obtain ⟨ptr, ord⟩ := firstOrdinalAt h clear ra op
  obtain ⟨cursor, len, err⟩ := opcodeMemory_token h clear ra op
  refine ⟨u, run, same, ready, stack, g.trans thread, receiver, ?_⟩
  rw [same]
  refine ⟨⟨saved, plain, header, slice, alt, depth, fields.1, kept⟩, fields.2, idx,
    ⟨?_, ?_, ?_, ctx.afterBytes kept⟩, ?_, ?_⟩
  all_goals simp (disch := decide) only [BitVec.add_assoc, result.engine regions h clear frame]
  · exact ptr
  · exact len.trans size
  · erw [cursor]
    rfl
  · exact ord
  exact err

end BtcLean.Impl.ISA.RV64.Execute
