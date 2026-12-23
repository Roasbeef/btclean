import BtcLean.Impl.ISA.RV64.EvalDupZeroKeyGrowth
import BtcLean.Impl.ISA.RV64.EvalInitialDupGrown

/-!
  # Installing the duplicated null item on RV64

  Checked claims:
  * The grown stack retains the original slots and one additional null vector.
  * The temporary is still null when the helper returns.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Dup

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {sp slot buf ptr : Word} {r : Nat → Word} {m : Memory}
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.SpendImages
variable {live : Word → Prop} {bias fn : Word} {t u : State} {bytes : List UInt8}
open Payload.Sequence (Context retain)
open StackItems (withRegion)
open Payload.Initial (Slots)
variable {data stop guard canary : Word}
open Payload.Sequence (retainedSpan)
open StackCopy (beforeMove bothArrays)
variable {dest addr : Word}
variable {items : StackItems.Items} {program : List UInt8} {next : Word}

open Payload.Sequence (Incoming)
open StackItems (withItems buffers withItems_buffers)

/-- Growth moves the original headers and installs another null item.
It preserves the temporary and the caller's protected reads. -/
theorem EmptyVectorCall.stored
    (ctx : Context p live m r bias fn sp guard canary data stop program)
    (h : EmptyVectorCall p live (bias + coreRV64EvalScriptBase) sp guard canary stop slot
      r m t items next)
    (slots : Heap.Fresh (beforeMove (withItems live items) slot items.length)
      p.readable p.writable 0 0 dest (48 * items.length))
    (grown : StackCopy.Grown (withItems live items)
      t.regs (sp + -112) slot dest 0 items.length t.mem [] u) :
    Incoming p live u.mem r (items ++ [(0, [])]) dest (2 * items.length) ∧
      Output.Header u.mem (sp + 648) 0 0 0 ∧
      Eval.Copy.Kept live sp (r 10) t.mem u.mem := by
  obtain ⟨_, _, header, top, earlier, keep⟩ := grown
  rw [h.stack] at header keep
  obtain ⟨contents, owned, _⟩ := h.inherited.contents
  have same : Eval.Copy.Kept live sp (r 10) t.mem u.mem :=
    fun _ _ span => keep _ _ (StackItems.prior _ span)
  have occupied := h.inherited.pos
  refine ⟨⟨by simp, by simp; omega,
    by simpa only [List.length_append, List.length_cons, List.length_nil] using header,
    ?_, h.inherited.position, h.inherited.marker⟩, h.item.after ?_, same⟩
  · have space : Heap.Fresh (withItems live items)
        p.readable p.writable 0 0 dest (48 * items.length) :=
      Payload.freshPrior slots (fun _ hx => .inl hx)
    have eq : buffers (items ++ [(0, [])]) = buffers items := by simp [buffers]
    have retained := owned.framed ctx.env.child ctx.copy.copy.stackVec.1 keep
    refine ⟨contents.append earlier retained top, ⟨?_, eq.symm ▸ owned.owned⟩, ?_⟩
    · intro a mem
      rcases List.mem_append.mp mem with old | added
      · exact owned.null a old
      simpa using added
    rw [← Nat.mul_assoc, ← withItems_buffers, eq, withItems_buffers]
    exact space
  intro i hi
  exact same _ _ ((ctx.env.caller.field 648 24 (by decide)).field i 8 hi)
    (((belowReader sp).field 648 24 (by decide)).field i 8 hi)
    ((ctx.copy.reserved.away.field 648 24 (by decide)).field i 8 hi)

end BtcLean.Impl.ISA.RV64.Eval.Dup
