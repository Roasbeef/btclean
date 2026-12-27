import BtcLean.Impl.ISA.X86.Chain.ReadNull

/-!
  # The parser of Core's script reader on x86-64

  `GetScriptOp` reads the opcode and the length of one token before it copies
  the data. This part has a proof on the first machine. Here it gets the form
  that the proof of the whole function uses.

  Checked claims:
  * `leads_parse`: the parser changes only the iterator, the opcode and 24
    bytes of its frame, and it stops where the data are copied or where the
    function returns.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Chain (BytesAt)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {heap : Memory} {u : Nat → Word} {g : Flags}
  {bytes : List UInt8} {sp iter dst vec ptr : Word}

/-- A run that ends with the claim. -/
theorem leads_trace {s t : State} {post : State → Prop} (path : Trace p s t) (done : post t) :
    Leads p lib s post := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact .done done
  | head step _ ih => exact .step step ih

/-- The parser from the point where the vector is empty. -/
theorem leads_parse (code : Linked p CoreBlockAMD64.image heap)
    (scratch : Owned (reads p) (writes p) 8 (sp, 24))
    (cursor : Owned (reads p) (writes p) 8 (iter, 8))
    (opcode : Owned (reads p) (writes p) 4 (dst, 4))
    (text : BytesAt (user p) ptr bytes heap) (small : bytes.length < 2 ^ 31)
    (one : Apart (sp, 24) (iter, 8)) (two : Apart (sp, 24) (dst, 4))
    (three : Apart (iter, 8) (dst, 4)) (at_ : readLE heap iter 8 = ptr)
    (mark : readLE heap dst 4 = 0xff#64) (u4 : u 4 = sp) (u5 : u 5 = iter) (u12 : u 12 = dst)
    (u3 : u 3 = vec) (u0 : u 0 = ptr + BitVec.ofNat 64 bytes.length)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64GetScriptOpBase + 72#64, u, g, heap, fs⟩
      fun t => GetOp.Parsed vec coreAMD64GetScriptOpBase ⟨sp, iter, dst⟩ fs heap ptr bytes t ∧
        Forward t.regs := by
  obtain ⟨textShown, textFixed⟩ := text.given.user
  have clear {a : Word} {n : Nat} (fix : Fixed (writes p) (a, n)) :
      (Core.Area.mk sp iter dst).Away a n :=
    ⟨(apart_fixed fix scratch.write .refl .refl).reads,
      (apart_fixed fix cursor.write .refl .refl).reads,
      (apart_fixed fix opcode.write .refl .refl).reads⟩
  have reader := code .getScriptOp
  have readerText := fixed_text reader
  simp only [CoreBlockAMD64.image, same_getScriptOp] at reader readerText
  have view : Core.ScriptRange heap ptr (ptr + word bytes.length) bytes := by
    refine ⟨?_, small, text.same⟩
    have := text.room
    rw [word, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have layout : (Core.Area.mk sp iter dst).Layout coreAMD64GetScriptOpBase
      TokenizerImages.coreAMD64GetOp heap ptr (ptr + word bytes.length) bytes :=
    ⟨⟨one.reads, two.reads, three.reads⟩, clear readerText, reader.1, clear textFixed, view⟩
  have run := GetOp.parseWithAccess (mode := some p) (vec := vec) (fs := fs)
    (w := ⟨sp, iter, dst⟩)
    (Need.some.mpr reader.2) (Need.some.mpr ⟨textShown.read, cursor.read, cursor.write,
      opcode.write⟩) u g layout ⟨u4, u5, u12, u3⟩ ⟨fun _ _ _ => rfl, at_, mark⟩ u0
  obtain ⟨_, t, path, done⟩ := run
  exact leads_trace (Trace.of path) ⟨done, (CheckedTrace.direction path).trans df⟩

end BtcLean.Impl.ISA.X86.Chain
