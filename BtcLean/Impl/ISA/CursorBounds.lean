import BtcLean.Impl.ISA.BarrierFrame

/-!
  # The processor cursor between tokenizer calls

  The scanner's invariant must allow the cursor word to change while
  keeping the goroutine, processor and end pointer identifiable.

  Checked claims:
  * A recorded reservation leaves the cursor in bounds, even when
    the allocated range ends at the exclusive end pointer.
  * Agreement on the three fixed words identifies the same buffer
    before and after caller stores.
-/

namespace BtcLean.Impl.ISA.Barrier

open BtcLean.Impl.Btcd.RiscV

/-- The next free slot is inside the buffer or exactly at its end. -/
def InRange (m : Memory) (p limit : Word) : Prop :=
  let cursor := readLE m (p + 0x2550) 8
  (first p).toNat ≤ cursor.toNat ∧ cursor.toNat ≤ limit.toNat

/-- The three protected words that identify the current processor
and its buffer. The mutable cursor is deliberately separate. -/
def Chain (safe : Word → Prop) (m : Memory) (g machine p limit : Word) : Prop :=
  let atWord := fun a v => safe a ∧ readLE m a 8 = v
  atWord (g + 48) machine ∧ atWord (machine + 208) p ∧ atWord (p + 0x2558) limit

/-- If the caller identifies the processor through the protected
pointer chain at entry, its cursor is in range at return. -/
def CursorAfter (safe : Word → Prop) (m out : Memory) (g : Word) : Prop :=
  ∀ machine p limit, Chain safe m g machine p limit → InRange out p limit

variable {m heap out : Memory} {safe live : Word → Prop}
  {g machine p limit start sp : Word} {size : Nat} {three : Bool}

/-- Preserving the three words preserves the identified processor. -/
theorem Chain.transport (chain : Chain safe m g machine p limit)
    (same : ∀ a, safe a → live a ∧ readLE heap a 8 = readLE m a 8) :
    Chain live heap g machine p limit := by
  have move (a v : Word) (h : safe a ∧ readLE m a 8 = v) :
      live a ∧ readLE heap a 8 = v :=
    ⟨(same _ h.1).1, (same _ h.1).2.trans h.2⟩
  exact ⟨move _ _ chain.1, move _ _ chain.2.1, move _ _ chain.2.2⟩

/-- Caller stores missing the protected words can precede a reservation. -/
theorem CursorAfter.prepend (next : CursorAfter live heap out g)
    (same : ∀ a, safe a → live a ∧ readLE heap a 8 = readLE m a 8) :
    CursorAfter safe m out g :=
  fun _ _ _ chain => next _ _ _ (chain.transport same)

/-- The reserved words fit without wrapping, so the next cursor lies
in the same buffer, including after reset or an exact fit. -/
theorem Buffer.after (buffer : Buffer m sp size g machine p start limit)
    (beginAt : (first p).toNat ≤ start.toNat)
    (room : (first p).toNat + (request three).toNat ≤ limit.toNat)
    (cursor : readLE out (p + 0x2550) 8 = selected three p start limit + request three) :
    CursorAfter safe m out g := by
  intro mach proc stop chain
  have machEq := chain.1.2.symm.trans buffer.thread
  subst mach
  have procEq := chain.2.1.2.symm.trans buffer.proc
  subst proc
  have endEq := chain.2.2.2.symm.trans buffer.stop
  subst stop
  obtain ⟨low, high⟩ := selected_range three beginAt room
  dsimp only [InRange]
  rw [cursor, (fits high).1]
  exact ⟨low.trans (Nat.le_add_right ..), high⟩

end BtcLean.Impl.ISA.Barrier
