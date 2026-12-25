import BtcLean.Impl.ISA.RV64.ExecuteCheckSigBack
import BtcLean.Impl.ISA.RV64.ExecuteRebase
import BtcLean.Impl.ISA.RV64.ExecuteWorld
import BtcLean.Impl.ISA.RV64.ScriptHashPop

/-!
  # Move the opcode loop across runtime calls on RV64

  Checked claims:
  * The loop also protects the records of the runtime.
  * The premises hold again after loop steps and after runtime calls.
  * A new object can join the fixed inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {p : Permissions} {H : GoHeap} {I J : Word → Prop} {m heap : Memory}
  {old g vm pair main x : Word} {depth cost : Nat}

/-- A byte outside the area lies outside every frame of the loop and of the
constructor. -/
theorem area_quiet (held : StackArea.Held p H ⟨base old, depth, 392⟩) (deep : 400 ≤ depth)
    (off : StackArea.Off ⟨base old, depth, 392⟩ x) :
    NewEngine.Clear old x 1 ∧ DisjointRead (dispatchBase old) 472 x 1 := by
  have gap : DisjointRead (base old - word 400) 792 x 1 :=
    ScriptHash.at_byte (held.off_low off deep (by dsimp only; omega))
  have part (a : Word) (o n : Nat) (eq : base old - word 400 + BitVec.ofNat 64 o = a)
      (fits : o + n ≤ 792) : DisjointRead a n x 1 := eq ▸ gap.storeField o n fits
  refine ⟨⟨part _ 496 296 ?_ (by decide), part _ 272 248 ?_ (by decide), ?_⟩,
    part _ 224 472 ?_ (by decide)⟩
  · simp only [base, child, word]; bv_omega
  · simp only [base, child, word]; bv_omega
  · have := part (Next.frame (child old)) 168 8 (by
      simp only [base, Next.frame, child, word]; bv_omega) (by decide)
    exact this
  · simp only [base, dispatchBase, child, word]; bv_omega

/-- A byte of the inputs is protected. -/
theorem Wide.input (mem : I x) : Wide H I old x :=
  .inl (.inl mem)

/-- A protected byte outside the constructor's frame is an input. -/
theorem Around.input (mem : Around I old x)
    (away : 296 ≤ (x - old).toNat) : I x :=
  mem.resolve_right fun slot => by bv_omega

/-- A protected range outside the constructor's frame consists of inputs. -/
theorem Around.span {a : Word} {n : Nat}
    (span : Span (Around I old) a n) (away : DisjointRead old 296 a n) : Span I a n :=
  ⟨span.1, fun i hi => (span.2 i hi).input (away i hi)⟩

/-- What preserves the inputs preserves the larger set too. -/
theorem Around.kept (kept : Preserved I old 296 m heap) :
    Preserved (Around I old) old 296 m heap :=
  fun a n span away => kept a n (Around.span span away) away

/-- What a handler keeps for its callers, for the larger set. -/
theorem CallersKept.around (kept : CallersKept I old vm m heap) :
    CallersKept (Around I old) old vm m heap :=
  ⟨kept.1, kept.2.1, kept.2.2.1, Around.kept kept.2.2.2⟩

namespace World

/-- An input is quiet. -/
theorem quiet (w : World p H I m old g vm pair main depth)
    (off : StackArea.Off ⟨base old, depth, 392⟩ x) (engine : 440 ≤ (x - vm).toNat)
    (items : 24 * 1003 ≤ (x - main).toNat) : Quiet old vm main x :=
  have ⟨clear, frames⟩ := area_quiet w.frame.held w.deep off
  ⟨clear, frames, ScriptHash.at_byte engine, ScriptHash.at_byte items⟩

/-- The premises of the loop, where the records of the runtime are protected
as well. -/
theorem wide (w : World p H I m old g vm pair main depth) {data cap : Word} {bytes : List UInt8}
    (script : ParseInput p I m old g data cap bytes) :
    LoopEnv p (Wide H I old) m old g vm pair main :=
  w.env.rebase (fun _ _ _ _ => rfl) (fun x mine => w.quiet (w.frame.held.records x mine)
    (w.engine.records mine) (w.items.records mine)) (script.rebase (fun _ _ => rfl) fun _ => .inl)

/-- The inputs survive a runtime call. -/
theorem kept (frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap) :
    Preserved I old 296 m heap := fun _ _ span _ =>
  Taproot.read_kept (P := I) frame.same span

/-- The premises after a runtime call. -/
theorem after (w : World p H I m old g vm pair main depth)
    (frame : GoFrame p H ⟨base old, depth, 392⟩ g I m heap) (grown : H.Grown cost m heap)
    {data cap : Word} {bytes : List UInt8} (script : ParseInput p I m old g data cap bytes) :
    World p H I heap old g vm pair main depth where
  env := by
    have := w.env.rebase (J := fun _ => False) (Around.kept (kept frame)) (fun _ => False.elim)
      (script.rebase (fun _ _ => rfl) fun _ => .inl)
    simpa only [or_false] using this
  frame := frame.rebase
  deep := w.deep
  engine := w.engine.after grown
  items := w.items.after grown

/-- The premises after steps of the loop. -/
theorem stepped (w : World p H I m old g vm pair main depth)
    (same : Preserved (Wide H I old) old 296 m heap)
    {data cap : Word} {bytes : List UInt8} (script : ParseInput p I m old g data cap bytes) :
    GoFrame p H ⟨base old, depth, 392⟩ g I m heap ∧ H.Grown 0 m heap ∧
      World p H I heap old g vm pair main depth := by
  have byte (x : Word) (mem : I x ∨ H.records x)
      (off : StackArea.Off ⟨base old, depth, 392⟩ x) : heap x = m x := by
    refine ScriptHash.byte_of_read (same x 1 ⟨?_, fun i hi => ?_⟩
      (area_quiet w.frame.held w.deep off).1.1)
    · have := x.isLt; omega
    · obtain rfl : i = 0 := by omega
      simpa using mem.elim Wide.input .inr
  obtain ⟨frame, grown⟩ := w.frame.quiet
    (fun x mine => byte x (.inr mine) (w.frame.held.records x mine))
    fun x mem => byte x (.inl mem) (w.frame.off x mem)
  exact ⟨frame, grown, w.after frame grown script⟩

/-- New objects join the inputs. -/
theorem protect (w : World p H I m old g vm pair main depth)
    (off : ∀ x, J x → StackArea.Off ⟨base old, depth, 392⟩ x)
    (safe : ∀ x, J x → H.Safe (base old) m x)
    (engine : ∀ x, J x → 440 ≤ (x - vm).toNat)
    (items : ∀ x, J x → 24 * 1003 ≤ (x - main).toNat)
    {data cap : Word} {bytes : List UInt8} (script : ParseInput p I m old g data cap bytes) :
    World p H (fun x => I x ∨ J x) m old g vm pair main depth where
  env := by
    have := w.env.rebase (fun _ _ _ _ => rfl)
      (fun x mem => w.quiet (off x mem) (engine x mem) (items x mem))
      (script.rebase (fun _ _ => rfl) fun _ => .inl)
    rwa [show (fun x => Around I old x ∨ J x) = Around (fun x => I x ∨ J x) old from
      funext fun x => propext (by unfold Around; tauto)] at this
  frame := w.frame.protect off safe
  deep := w.deep
  engine := { w.engine with apart := fun x mem => mem.elim (w.engine.apart x) (engine x) }
  items := { w.items with apart := fun x mem => mem.elim (w.items.apart x) (items x) }

end World

end BtcLean.Impl.ISA.RV64.Execute
