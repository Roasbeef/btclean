import BtcLean.Impl.ISA.RV64.EvalRejectSize

/-!
  # Freeing the reader allocation on a size error

  An oversized push has no stack copy. Once the reader has returned,
  the delete call may overwrite the entire 112-byte reader frame as
  well as the released buffer.

  Checked claims:
  * Neither region belongs to the live set for the delete call.
  * The interpreter restores the original link and saved registers.
  * Every protected external read sees the specified initialization
    apart from the optional four-byte error output.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Verify (report)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {m : Memory} {response : State → Option State}
  {sp base guard canary data stop buf a : Word} {r : Nat → Word} {s : State}
  {token : Script.Token} {n k : Nat}

/-- Only the original live bytes outside the retired reader frame
remain protected at the error cleanup call. -/
def remaining (live : Word → Prop) (sp x : Word) : Prop :=
  live x ∧ 112 ≤ (x - (sp + -112)).toNat

/-- A live span outside the reader frame remains protected. -/
theorem remainingSpan (span : Span live a n) (gap : DisjointRead (sp + -112) 112 a n) :
    Span (remaining live sp) a n :=
  ⟨span.1, fun i hi => ⟨span.2 i hi, gap i hi⟩⟩

/-- The delete contract allows both deallocation and ordinary stack spills. -/
theorem freeOnError (child : Span live (sp + -112) 112)
    (alloc : Heap.Fresh live p.readable p.writable 0 0 buf n) :
    Span (fun x => ¬remaining live sp x) buf n ∧
    Span (fun x => ¬remaining live sp x) (sp + -112) 112 := by
  refine ⟨⟨alloc.2.1.1, fun i hi h => alloc.1.2.2.2 i hi h.1⟩, child.1, ?_⟩
  intro i hi h
  have bad := h.2
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at bad
  omega

/-- A failed interpreter preserves the caller's live bytes outside
the private frames and the initialized execution data and error. -/
def Rejected (live : Word → Prop) (sp : Word) (r : Nat → Word) (m : Memory) (t : State) : Prop :=
  t.pc = r 1 ∧ GetOp.Restored r t.regs ∧ t.regs 10 = 0 ∧
  (r 16 ≠ 0 → (readLE t.mem (r 16) 4).truncate 32 = 5) ∧
  ∀ a n, Span live a n → DisjointRead (sp + -112) 112 a n → DisjointRead sp 1744 a n →
    (r 16 ≠ 0 → DisjointRead (r 16) 4 a n) → readLE t.mem a n = readLE (pending r m) a n

/-- On the error branch the release targets the live reader allocation,
with no requirement to preserve the old allocation or the child frame. -/
def Discard (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base sp : Word) (n : Nat) (start : State) : Prop :=
  ∀ buf s, Allocated p live response base sp buf n start s →
    Heap.Fresh live p.readable p.writable 0 0 buf n →
    Span (fun x => ¬remaining live sp x) buf n →
    Span (fun x => ¬remaining live sp x) (sp + -112) 112 →
    Releases p (remaining live sp) response base sp buf n s

/-- The actual oversized read releases the allocation before returning
false with status five and the original caller's registers. -/
theorem discard
    (env : Inputs p live m base sp guard data k)
    (text : Text.Mapped base coreRV64EvalScript m) (code : Span live base coreRV64EvalScript.size)
    (child : Span p.writable (sp + -112) 112)
    (cell : Span live (base + 0x6bba48#64) 8)
    (low : DisjointRead (sp + -112) 112 (base + 0x6bba48#64) 8)
    (key : DisjointRead (sp + -112) 112 guard 8)
    (status : r 16 ≠ 0 → Span live (r 16) 4 ∧ DisjointRead (sp + -112) 112 (r 16) 4)
    (del : GetOp.deletePC (base + 0xa50a) = base + 0x20e1ae)
    (first : Allocated p live response base sp buf token.data.length ⟨base, r, m⟩ s)
    (ready : Decoded p live base sp guard canary data stop buf token r m s)
    (large : 520 < token.data.length)
    (runtime : Discard p live response base sp token.data.length ⟨base, r, m⟩) :
    ∃ back, ViaDelete p (remaining live sp) response base sp buf token.data.length s back ∧
      Returns p back (Rejected live sp r m) := by
  obtain ⟨pc, rs, mem⟩ := s
  obtain ⟨site, ⟨top, gp, tp, _, _, err⟩, ok, _, _, _, _, _, _, _, _, _, _, reader, vec,
    prior, saved, before, exit, kept, _⟩ := ready
  dsimp only at site top gp tp err ok vec kept
  subst pc
  obtain ⟨free, spill⟩ := freeOnError env.child reader
  have drop := runtime buf _ first reader free spill
  unfold Allocated at first
  have image := first.mapped text exit.exec code
  have slot := kept.slot env.caller
  obtain ⟨regs, path, stk, g, th, no, cur, last⟩ :=
    rejectSize image exit.exec exit.access exit.aligned top ok
      ((slot 336 (by decide) (by decide) (by decide)).trans exit.alt)
      ((slot 344 (by decide) (by decide) (by decide)).trans exit.last)
      (by rw [err]; exact fun h => (exit.out h).1) reader vec large
  rw [err] at path
  have fits : 0 + 1408 ≤ coreRV64EvalScript.size := by decide +kernel
  have mapped := region_mapped image 0 1408
  have fetch := region_span exit.exec.2 fits
  have span := region_span code fits
  rw [BitVec.add_zero] at mapped fetch span
  have ex : TextAccess p base body.size := ⟨exit.exec.1, fetch⟩
  have liveText : Span live base body.size := span
  obtain ⟨protectedText, loaded, exec⟩ := env.release
  rw [del] at protectedText loaded exec
  have destroy := first.mapped loaded exec protectedText
  have safe (off : Word) (hi : off.toNat + 8 ≤ 1744) :
      readLE (report mem (r 16) 5) (sp + off) 8 = readLE mem (sp + off) 8 := by
    apply statusRead
    intro h
    simpa using (exit.out h).2.field off.toNat 8 hi
  obtain ⟨read, ptr, gap, sep, valid, value, outside, away⟩ := exit.check
  have check : Canary p (report mem (r 16) 5) base sp guard canary r :=
    ⟨read, (statusRead sep.2.2).trans ((kept.external cell low gap).trans ptr), gap, sep,
      valid, (statusRead away.2.2).trans ((kept.external env.key key outside).trans value),
      outside, away⟩
  have cap := vec.1.2.2
  rw [BitVec.add_assoc] at cap
  obtain ⟨back, release, pre, final, run, ret, step, addr, abi, result, stable⟩ :=
    returns_released path (path.mapped mapped ex.2) ex
      (remainingSpan liveText (writableApart child ex.2))
      (path.mapped destroy exec.2) exec exit.access (callerAligned env.aligned)
      (remainingSpan env.caller (belowReader _)) exit.stack exit.link check
      (remainingSpan cell low) (remainingSpan env.key key) exit.saved
      (fun off lo hi => (safe off hi).trans
        ((slot off hi (by omega) (by omega)).trans (exit.kept off lo hi)))
      stk (g.trans gp) (th.trans tp) cur last ((safe _ (by decide)).trans vec.1.1)
      reader.1.1 ((safe _ (by decide)).trans cap) drop
  refine ⟨back, release, pre, final, run, ret, step, addr, abi, result.trans no, ?_, ?_⟩
  · intro nz
    rw [stable.read (remainingSpan (status nz).1 (status nz).2), report,
      ite_eq_right nz, readLE_store32]
    rfl
  · intro a n region below parent clear
    rw [stable.read (remainingSpan region below), statusRead clear,
      kept.external region below parent, before _ _ below parent]

end BtcLean.Impl.ISA.RV64.Eval.Payload
