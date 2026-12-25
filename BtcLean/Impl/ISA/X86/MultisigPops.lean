import BtcLean.Impl.ISA.X86.MultisigBlock
import BtcLean.Impl.ISA.X86.MultisigNeeds
import BtcLean.Impl.ISA.X86.PopNumber

/-!
  # btcd's opcodeCheckMultiSig takes operands off the stack on x86-64

  Checked claims:
  * nipN returns the slice of the top operand.
  * PopInt returns the number of the top operand.
  * Both make the main stack shorter by one item and keep every other fact
    between two steps.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.ScriptNum (decode)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop} {sp ret : Word}
  {depth : Nat} {c : Call} {cur : Cursor} {index i ops cost fee hashFee checkFee : Nat}
  {flags : Script.Flags} {script : List UInt8} {start first m : Memory} {l : Fields} {x : Item}
  {u : State} {a : StackArea}

/-- A row of the main stack still holds its slice. -/
theorem Env.row_now (env : Env p I c cur index flags script start)
    (f : GoFrame p H a c.thread I start m) (at_ : c.items[i]? = some x) :
    SliceAt m (StackPush.slot c.main (c.below + i)) x.ptr (word x.bytes.length) (word x.cap) := by
  obtain ⟨span, one, two, three⟩ := env.rows i x at_
  have own := span.mono fun _ h => h.2
  exact ⟨(f.read (own.field 0 8 (by decide))).trans one,
    (f.read (own.field 8 8 (by decide))).trans two,
    (f.read (own.field 16 8 (by decide))).trans three⟩

/-- A position on the stack is below the limit. -/
theorem Env.high (env : Env p I c cur index flags script start) (at_ : c.items[i]? = some x) :
    c.below + i + 1 ≤ 1000 := by
  have := (List.getElem?_eq_some_iff.mp at_).1
  have := env.height
  omega

/-- The word after the address of the stack. -/
private theorem size_at (vm : Word) : vm + 288 + 8 = vm + 296 := by
  rw [BitVec.add_assoc]
  rfl

/-- The facts after a pop. -/
private theorem popped {k n : Nat}
    (h : Paused p H I sp depth c start first (c.below + i + 1) ops cost l m) {heap : Memory}
    (e : GoEffect p writerAssert H sp ([(c.vm + 288 + 8, 8)] ++ [(sp, n)]) k m heap)
    (b : Stage p H layout (gaps c.vm) sp c.thread depth I start first l (cost + k) heap)
    (few : n ≤ layout.top) (size : readLE heap (c.vm + 288 + 8) 8 = word (c.below + i)) :
    Paused p H I sp depth c start first (c.below + i) ops (cost + k) l heap ∧
      GoSpent H sp [(c.vm + 296, 8), (sp + word 0, n)] k m heap := by
  rw [size_at] at e size
  have zero : sp + word 0 = sp := BitVec.add_zero sp
  have own := h.lent _ (.tail _ (.head _))
  refine ⟨⟨b, fun q mem => (h.lent q mem).after e.grown, size,
    (e.read own.safe fun r one => ?_).trans h.count⟩, ?_⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at one
    rcases one with rfl | rfl
    · exact Segwit.gap_disjoint (sp := c.vm) (b := 296) (k := 8) (c := 376) (n := 8) (by decide)
        (by decide) (by decide)
    have := own.frame h.frame (off := 0) (l := n) (by dsimp only; omega)
    rwa [zero] at this
  rw [zero]
  exact ⟨e.grown, e.kept⟩

/-- nipN takes the top operand off the main stack. -/
theorem Paused.nip (h : Paused p H I sp depth c start first (c.below + i + 1) ops cost l m)
    (env : Env p I c cur index flags script start)
    (needs : Needs p lib H depth fee hashFee checkFee I start)
    (at_ : Enters btcdAMD64NipNBase ret sp c.thread m u) (canonical : ret.toNat < 2 ^ 47)
    (u0 : u.regs 0 = c.vm + 288) (u3 : u.regs 3 = 0) (item : c.items[i]? = some x)
    (avoid : Avoid l [(0, 16)] layout.top) :
    CheckedArrives p u fun t => (Runs ret sp c.thread t ∧ t.regs 0 = x.ptr ∧
        t.regs 3 = word x.bytes.length ∧ t.regs 1 = word x.cap ∧ t.regs 7 = 0) ∧
      Paused p H I sp depth c start first (c.below + i) ops cost l t.mem ∧
      GoSpent H sp [(c.vm + 296, 8), (sp + word 0, 16)] 0 m t.mem := by
  have deep := needs.room
  have high := env.high item
  have fields := env.fixed.1.field 288 8 (by decide)
  have mine : Span (Seen p I) (c.vm + 288) 8 :=
    ⟨fields.1, fun i hi => ⟨(env.engine.field 288 8 (by decide)).2 i hi, fields.2 i hi⟩⟩
  refine arrives_mono (h.stage.removed (n := c.below + i) (main := c.main)
    (by rw [size_at]; exact .head _) at_ canonical needs.nip needs.user (by omega) u0 u3
    (seen_source h.frame mine) ((h.frame.read fields).trans env.header.1)
    (by rw [size_at]; exact h.lent _ (.head _)) (by rw [size_at]; exact h.items) (by omega)
    (seen_source h.frame (env.rows i x item).1) (env.row_now h.frame item) avoid (by decide))
    fun t ⟨regs, e, b, size⟩ => ?_
  exact ⟨regs, popped h (k := 0) e b (by decide) size⟩

/-- PopInt takes the top operand off the main stack and returns its number. -/
theorem Paused.number (h : Paused p H I sp depth c start first (c.below + i + 1) ops cost l m)
    (env : Env p I c cur index flags script start)
    (needs : Needs p lib H depth fee hashFee checkFee I start)
    (at_ : Enters btcdAMD64StackPopIntBase ret sp c.thread m u) (canonical : ret.toNat < 2 ^ 47)
    (u0 : u.regs 0 = c.vm + 288) (item : c.items[i]? = some x) (few : x.bytes.length ≤ 4)
    (avoid : Avoid l [(0, 8)] layout.top) :
    CheckedArrives p u fun t => (Runs ret sp c.thread t ∧
        t.regs 0 = BitVec.ofInt 64 (decode x.bytes) ∧ t.regs 3 = 0) ∧
      Paused p H I sp depth c start first (c.below + i) ops cost l t.mem ∧
      GoSpent H sp [(c.vm + 296, 8), (sp + word 0, 8)] 0 m t.mem := by
  have deep := needs.room
  have some' := needs.deep
  have high := env.high item
  have inner : 8 + (depth - 8) ≤ depth := by omega
  have k := h.stage.kept.entered at_ some'
  have engine {off n : Nat} (span : Span I (c.vm + BitVec.ofNat 64 off) n) (fits : off + n ≤ 440) :
      Span (Seen p I) (c.vm + BitVec.ofNat 64 off) n :=
    ⟨span.1, fun i hi => ⟨(env.engine.field off n fits).2 i hi, span.2 i hi⟩⟩
  have head := engine (env.fixed.1.field 288 8 (by decide)) (by decide)
  have lax := engine (off := 312) (n := 1) (by
    have := env.fixed.2.1.field 8 1 (by decide)
    rwa [BitVec.add_assoc] at this) (by decide)
  have mem : x ∈ c.items := List.mem_of_getElem? item
  obtain ⟨bytes, stored, _⟩ := env.items x mem
  have own := h.lent _ (.head _)
  have lend {b : Word} {n : Nat} (span : Span (Seen p I) b n) :
      Source p H ⟨u.regs 4, depth - 8, 16⟩ u.mem b n ∧ readLE u.mem b n = readLE start b n :=
    ⟨h.stage.kept.passes at_ inner (by decide) (seen_source h.frame span),
      (k.word (seen_source h.frame span)).trans (h.frame.read (span.mono fun _ h => h.2))⟩
  have row := env.rows i x item
  have f := k.frame
  refine arrives_mono (PopNumber.popInt_run (n := c.below + i) (main := c.main) (ptr := x.ptr)
    (cap := word x.cap) (bytes := x.bytes)
    (at_.enter h.frame needs.pop inner (by decide) canonical) needs.pop needs.nip needs.number
    needs.user (by omega) u0 (lend head).1 ((lend head).2.trans env.header.1)
    (by rw [size_at]; exact at_.owned h.frame inner (by decide) own)
    (by rw [size_at]; exact (k.word (.owned own)).trans h.items) (by omega) (lend row.1).1
    (env.row_now f item)
    (by rw [show c.vm + 288 + 24 = c.vm + 312 by rw [BitVec.add_assoc]; rfl]
        exact ⟨(lend lax).1, (lend lax).2.trans env.lax⟩)
    (lend bytes).1 (fun i hi => (f.same _ (bytes.2 i hi).2).trans (stored i hi))
    (by rw [size_at]; exact fun i hi => own.apart _ (bytes.2 i hi).2) few)
    fun t ⟨back, t0, t3, size, effect⟩ => ?_
  have ⟨e, b⟩ := h.stage.visit (qs := [(c.vm + 288 + 8, 8)]) at_ some' effect
    (fun q mem => by rw [List.mem_singleton.mp mem, size_at]; exact .head _)
    (fun q mem => by obtain rfl := List.mem_singleton.mp mem; rw [size_at]; exact own) avoid
    (by decide)
  exact ⟨⟨at_.back back, t0, t3⟩, popped h (k := 0) e b (by decide) size⟩

end BtcLean.Impl.ISA.X86.Multisig
