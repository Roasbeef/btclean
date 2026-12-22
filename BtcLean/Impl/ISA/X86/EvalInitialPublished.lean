import BtcLean.Impl.ISA.X86.EvalInitialGrow
import BtcLean.Impl.ISA.X86.EvalPayloadSequenceFinish

/-!
  # Publishing the empty signature and key in x86-64 EvalScript

  The final reader release follows the normal delete and return path.
  Preserving the full array includes the null signature header.
  Payload ownership is required for the key alone.

  Checked claims:
  * The final position, status and service writes leave both slots intact.
  * The returned state restores the caller and reports interpreter success.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Payload.Initial

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open StackCopy (DataAllocation)
open StackItems (Items withItems withRegion Contents Backed)
open Numeric (LiveExit handler_eq transfer childGap stackAfterRead)
open Sequence

set_option maxRecDepth 65536

variable {live : Word → Prop} {p : Permissions} {m heap out : Memory} {f : Flags}
  {r regs : Nat → Word}
  {base bias fn sp low fs canary stack old array ptr buf a err ret data stop current : Word}
  {op : UInt8} {tail rest bytes : List UInt8} {token : Script.Token}
  {n d cap k count : Nat} {items : Items} {tokens : List Script.Token}
  {s t u : State} {response : State → Option State}
  {suffix program : List UInt8} {loop call : State} {site cursor : Word}

/-- The caller sees the exact stack vector and payloads, the original
saved registers and the ordinary interpreter success status. -/
def Published (p : Permissions) (live : Word → Prop) (r : Nat → Word)
    (sp low fs err ret array : Word) (count : Nat) (items : Items)
    (m : Memory) (t : State) : Prop :=
  t.pc = ret ∧ t.fsBase = fs ∧ GetOp.Restored r t.regs ∧ t.regs 0 = 1 ∧
    Output.Header t.mem (r 7) array (array + word (24 * items.length))
      (array + word (24 * count)) ∧
    items.length ≤ count ∧ Entries p live t.mem array count items ∧
    Numeric.Effects live r low sp err m t.mem ∧
    ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code m →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code t.mem

/-- Preserving all reads in the allocated arrays and payloads
preserves each header, including the null signature. -/
theorem Slots.afterReads (stored : Slots p live heap stack items array count buf cap)
    (keep : ∀ a j, Span (occupied live array count items) a j →
      (∀ b n, Span live b n → DisjointRead b n a j) → readLE out a j = readLE heap a j) :
    Entries p live out array count items := by
  obtain ⟨contents, owned, slots⟩ := stored.contents
  refine ⟨contents.after (StackItems.headersOfReads ?_) (owned.protectedReads ?_), owned, slots⟩
  · intro i j bound
    have room := bound.trans (Nat.mul_le_mul_left 24 stored.fits)
    exact keep _ _ ((StackItems.regionSpan _ slots.2.1.1).field i j room)
      fun _ _ span => (slots.apart (StackItems.prior items span)).flip.field i j room
  exact fun _ _ span => keep _ _ (span.mono fun _ h => .inl h)

/-- The terminal reader release, position increment and success
write keep every occupied slot and each nonempty payload. -/
theorem Slots.returned (stored : Slots p live heap (r 7) items array count buf cap)
    (env : Inputs p live m r base sp low fs err canary data k)
    (stable : Heap.Preserved (protect live low array count items)
      (sp - 8) 8 (reportSuccess (increment heap sp) err) out) :
    Entries p live out array count items := by
  have link : Span live (sp - 8) 8 := by
    rw [linkAt env.copy.depth]
    exact env.copy.frame.field 112 8 (by decide)
  have scratch : Span live (low + 16) 112 := by
    simpa using env.copy.frame.field 0 112 (by decide)
  apply stored.afterReads
  intro a j span gap
  exact (stable _ _ (protectedSpan span (gap _ _ scratch)) (gap _ _ link)).trans
    (final_read (gap _ _ (env.reserved.frame.field 108 4 (by decide)))
      fun nz => gap _ _ (env.reserved.status nz).1)

/-- A balanced interpreter with no bytes remaining performs the
real reader release and returns the complete stack to its caller. -/
theorem finish (env : Inputs p live m r base sp low fs err canary data k)
    (image : Mapped base coreAMD64EvalScript m)
    (exit : ExitFrame p heap base sp fs ret err r)
    (frame : Frame p live r m low sp fs err ret stop t.mem)
    (stored : Slots p live t.mem (r 7) items array count buf cap)
    (reader : Output.Header t.mem (sp + 288#64) buf current (buf + word cap))
    (pc : t.pc = base + 723) (tls : t.fsBase = fs)
    (regs : Live sp (r 6) t.regs)
    (consumed : readLE t.mem (sp + 184#64) 8 = stop)
    (cleanup : Releases p (protect live low array count items) response base sp buf cap t) :
    ∃ back, ViaDelete p (protect live low array count items) response base sp buf cap t back ∧
      Returns p back (Published p live r sp low fs err ret array count items m) := by
  have mapped := frame.mapped image exit.exec env.reserved.image
  have del := frame.mapped env.release.2.1 env.release.2.2 env.release.1
  have limit := reader.2.2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at limit
  have call : (⟨base + 723, t.regs, t.flags, t.mem, fs⟩ : State) = t := by rw [← pc, ← tls]
  rw [← call] at cleanup
  obtain ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes, stable⟩ :=
    finishAfterLimit (site := base + 723) (regs := t.regs) (f := t.flags) (out := t.mem)
      (n := cap) (buf := buf) (fun _ _ => callerSpan array count items)
      env exit mapped del frame.saved frame.slot frame.one frame.alt frame.endAlt frame.depth
      (consumed.trans frame.last.symm) ⟨_, .refl, rfl, rfl, rfl, regs.1, regs.2.1⟩
      reader.1 stored.reader.1.1 limit cleanup
  rw [call] at via
  obtain ⟨outer, effects⟩ := frame.returned env stored.header stable
  refine ⟨back, via, before, after, path, dec, step, caller, thread, abi, yes,
    outer, stored.fits, stored.returned env stable, effects, ?_⟩
  intro a code initial ex span
  have kept := callerSpan array count items span
    (Output.narrow (textAway env.copy.write ex) (by decide))
  exact Eval.preserve (path.tail step) (via.mapped (frame.mapped initial ex span) ex kept) ex

end BtcLean.Impl.ISA.X86.Eval.Payload.Initial
