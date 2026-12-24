import BtcLean.Impl.ISA.X86.EvalEmptySlots

/-!
  # Returning a stack whose last x86-64 item is empty

  At the end of the script a reader that once owned a payload is
  released. A reader that never allocated needs no release, and the
  epilogue returns without any runtime call.

  Checked claims:
  * Both exits return success with the complete represented stack.
  * The caller's registers, live reads and executable images survive.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation beforeMove)
open StackItems (Items withItems withRegion Contents Backed)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {r : Nat → Word}
  {base bias sp low fs canary stack old array buf err ret data stop cursor : Word}
  {op : UInt8} {program : List UInt8} {cap k : Nat} {items : Items}
  {s t : State} {response : State → Option State}

/-- An empty buffer adds no address to the live set. -/
theorem withNullBuffer (live : Word → Prop) (buf : Word) : withBuffer live buf 0 = live := by
  funext x
  simp [withBuffer]

/-- An exhausted script with a reader that owns storage releases it
at its original capacity and publishes every item. -/
theorem NullPushed.release
    (h : NullPushed p live r m base low sp fs err ret stop array buf cap stop items t)
    (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (fits : items.length + 1 ≤ 2 * items.length)
    (reader : DataAllocation live p buf cap)
    (cleanup : Releases p (protect live low array (2 * items.length) (items ++ [(0, [])]))
      response base sp buf cap t) :
    ∃ back, ViaDelete p (protect live low array (2 * items.length) (items ++ [(0, [])]))
        response base sp buf cap t back ∧
      Returns p back (Published p live r sp low fs err ret array (2 * items.length)
        (items ++ [(0, [])]) m) := by
  have slots : Slots p live t.mem (r 7) (items ++ [(0, [])]) array (2 * items.length) buf cap := by
    refine installedSlots (by simp) (by simpa using fits) ?_ h.stored reader
    simpa [spareSlot] using h.head
  exact finish env image exit h.frame slots h.reader.1 h.pc h.tls h.regs h.iter cleanup

/-- With a null reader the balanced interpreter reports success and
returns directly. The final writes miss the array and every payload. -/
theorem NullPushed.returns
    (h : NullPushed p live r m base low sp fs err ret stop array 0 0 stop items t)
    (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (fits : items.length + 1 ≤ 2 * items.length) :
    Returns p t (Published p live r sp low fs err ret array (2 * items.length)
      (items ++ [(0, [])]) m) := by
  have entries := h.stored
  rw [withNullBuffer] at entries
  obtain ⟨contents, owned, slots⟩ := entries
  have frame := h.frame
  have now : ExitFrame p t.mem base sp fs ret err r :=
    { exit with
      image := frame.mapped image exit.exec env.reserved.image
      kept := frame.saved
      slot := frame.slot
      one := frame.one
      empty := h.reader.1.1
      alt := frame.alt
      last := frame.endAlt }
  have head : Output.Header t.mem (r 7) array
      (array + word (24 * (items ++ [(0, [])]).length))
      (array + word (24 * (2 * items.length))) := by
    simpa [spareSlot] using h.head
  have start : (⟨base + 723, t.regs, t.flags, t.mem, fs⟩ : State) = t := by rw [← h.pc, ← h.tls]
  obtain ⟨before, after, path, dec, step, caller, thread, abi, yes, same⟩ :=
    returns_balanced (f := t.flags) (fs := fs) now h.regs.1 h.regs.2.1
      (h.iter.trans frame.last.symm) frame.depth
  rw [start] at path
  obtain ⟨outer, effects⟩ :=
    frame.returned env head (out := after.mem) fun a k _ _ => by rw [same]
  have counter : Span live (sp + 108#64) 4 := env.reserved.frame.field 108 4 (by decide)
  have kept {a : Word} {j : Nat} (gap : ∀ b n, Span live b n → DisjointRead b n a j) :
      readLE after.mem a j = readLE t.mem a j := by
    rw [same]
    exact final_read (gap _ _ counter) fun nz => gap _ _ (env.reserved.status nz).1
  refine ⟨before, after, path, dec, step, caller, thread, abi, yes, outer, by simpa using fits,
    ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩,
    effects, ?_⟩
  · intro i j bound
    have room := bound.trans (Nat.mul_le_mul_left 24 (by simpa using fits))
    exact kept fun _ _ span => (slots.apart (StackItems.prior _ span)).flip.field i j room
  · exact fun _ _ _ gap => kept gap
  intro a code initial ex span
  exact Eval.preserve (path.tail step) (frame.mapped initial ex span) ex

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
