import BtcLean.Impl.ISA.RV64.Chain.SigOps
import BtcLean.Impl.ISA.RV64.GetOpClear

/-!
  # The parser of Core's script reader on RV64

  `GetScriptOp` reads the opcode and the length of one token before it copies
  the data. This part has a proof on the first machine. Here it gets the form
  that the proof of the whole function uses.

  Checked claims:
  * `leads_parse`: the parser changes only the iterator, the opcode and 24
    bytes of its frame, and it stops where the data are copied or where the
    function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE DisjointRead)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {m heap : Memory} {u : Nat → Word}
  {bytes : List UInt8} {sp iter dst vec ptr : Word}

private theorem same_reader : coreRV64GetScriptOp = TokenizerImages.coreRV64GetOp := by
  delta coreRV64GetScriptOp TokenizerImages.coreRV64GetOp
  exact Eq.refl _

/-- Reads that agree outside the three ranges of the parser. -/
theorem kept_changes (h : (Core.Area.mk sp iter dst).Kept m heap) :
    Changes [(iter, 8), (dst, 4), (sp, 24)] m heap := by
  intro x gap
  have one (r) (mem : r ∈ [(iter, 8), (dst, 4), (sp, 24)]) : DisjointRead r.1 r.2 x 1 := by
    intro i lt
    obtain rfl : i = 0 := by omega
    simpa using gap r mem
  have eq := h x 1 ⟨one (sp, 24) (by simp), one (iter, 8) (by simp), one (dst, 4) (by simp)⟩
  rw [Btcd.RiscV.readByte, Btcd.RiscV.readByte] at eq
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- A run that ends with the claim. -/
theorem leads_trace {s t : State} {post : State → Prop} (path : Trace p s t) (done : post t) :
    Leads p lib s post := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done done
  | head step _ ih => exact .step step ih

/-- The parser from the point where the vector is empty. -/
theorem leads_parse (code : Loaded p (CoreBlockRV64.image .getScriptOp) heap)
    (scratch : Owned p.readable p.writable 8 (sp, 24))
    (cursor : Owned p.readable p.writable 8 (iter, 8))
    (opcode : Owned p.readable p.writable 4 (dst, 4))
    (text : BytesAt p ptr bytes heap) (small : bytes.length < 2 ^ 31)
    (one : Apart (sp, 24) (iter, 8)) (two : Apart (sp, 24) (dst, 4))
    (three : Apart (iter, 8) (dst, 4)) (at_ : readLE heap iter 8 = ptr)
    (mark : readLE heap dst 4 = 0xff#64) (u2 : u 2 = sp) (u8 : u 8 = iter) (u12 : u 12 = dst)
    (u13 : u 13 = vec) (u11 : u 11 = ptr + BitVec.ofNat 64 bytes.length) :
    Leads p lib ⟨coreRV64GetScriptOpBase + 56#64, u, heap⟩
      (GetOp.Parsed vec coreRV64GetScriptOpBase ⟨sp, iter, dst⟩ u heap ptr bytes) := by
  have clear {a : Word} {n : Nat} (fix : Fixed p.writable (a, n)) :
      (Core.Area.mk sp iter dst).Away a n :=
    ⟨(apart_fixed fix scratch.write .refl .refl).reads,
      (apart_fixed fix cursor.write .refl .refl).reads,
      (apart_fixed fix opcode.write .refl .refl).reads⟩
  obtain ⟨mapped, access⟩ := code
  simp only [CoreBlockRV64.image, same_reader] at mapped access
  have view : Core.ScriptRange heap ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have layout : (Core.Area.mk sp iter dst).Layout coreRV64GetScriptOpBase
      TokenizerImages.coreRV64GetOp heap ptr (ptr + word bytes.length) bytes :=
    ⟨⟨one.reads, two.reads, three.reads⟩, clear (fixed_text access), mapped,
      clear text.given.fixed, view⟩
  have run := GetOp.parseWithAccess (mode := some p) (vec := vec) (initial := u)
    (Need.some.mpr access)
    (Need.some.mpr ⟨text.given.shown.read, by region, by region, by region, scratch.read,
      scratch.write, scratch.aligned⟩) u layout
    ⟨u2, u8, u12, u13, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨fun _ _ _ => rfl, at_, mark⟩ u11
  obtain ⟨t, path, done⟩ := run
  exact leads_trace (Trace.of path) done

end BtcLean.Impl.ISA.RV64.Chain
