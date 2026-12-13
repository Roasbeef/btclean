import BtcLean.Impl.ISA.RV64.Pair

/-!
  # Logging overwritten pointers in the RV64 tokenizer

  Checked claims:
  * The linked branch calls the two-word stub, reserves space,
    fills both slots and reaches the receiver store with the new
    pointer and the old pointer logged in that order.
  * The caller retains protected memory throughout the reservation
    and any mapped flush.
-/

namespace BtcLean.Impl.ISA.RV64.Next.Pair

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.TokenizerImages BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Barrier (Recorded selected)
open BtcLean.Impl.ISA.RV64 (Span)

set_option maxRecDepth 8192

/-- The pointer which the caller is about to publish. -/
def incoming (r : Nat → Word) : PointerUpdate → Word
  | .directOpcode | .prefixOpcode => r 5
  | .directData => r 6
  | .prefixData => r 9
  | .failure _ => r 10

variable {respond : State → Option State} {protect live : Word → Prop}
  {machine p start limit : Word} {r u : Nat → Word} {m : Memory}
  {kind : PointerUpdate}

/-- All caller registers used by the stores hold their staged values. -/
def Retains (expected actual : Nat → Word) : Prop :=
  ∀ i, 1 < i → i < 31 → i ≠ 24 → actual i = expected i

private theorem aligned (kind : PointerUpdate) : link kind &&& ~~~1 = link kind := by
  cases kind <;> (try rename_i why; cases why) <;> decide

/-- The two stores use the original new value and the old receiver field. -/
theorem words (regs : Retains (staged r m kind) u) :
    values u kind = [incoming r kind, previous r m kind] := by
  have r5 := regs 5 (by decide) (by decide) (by decide)
  have r6 := regs 6 (by decide) (by decide) (by decide)
  have r9 := regs 9 (by decide) (by decide) (by decide)
  have r10 := regs 10 (by decide) (by decide) (by decide)
  cases kind <;> simp only [values, incoming, r5, r6, r9, r10] <;> rfl

/-- For each enabled two-word update the linked code records the new
pointer and original field, then reaches the receiver store. -/
theorem log (r : Nat → Word) (m : Memory) (kind : PointerUpdate)
    (mapped : Mapped btcdRV64NextBase btcdRV64Next m)
    (code : Span protect btcdRV64NextBase btcdRV64Next.size)
    (tramp : Mapped btcdRV64GCWriteBarrier2TrampolineBase
      btcdRV64GCWriteBarrier2Trampoline m)
    (ready : Available false respond protect live machine p start limit m (r 2) (r 27)
      (link kind)) :
    ∃ t, Through step (Barrier.FlushCall respond) ⟨branch kind, r, m⟩ t ∧
      t.pc = joinPC kind ∧ Keeps protect m t.mem ∧
      Recorded t.mem p (selected false p start limit)
        [incoming r kind, previous r m kind] ∧
      Retains (staged r m kind) t.regs := by
  obtain ⟨s, path, pc, mem, back, args⟩ := call r m kind mapped tramp
  have rsp : s.regs 2 = r 2 := by
    rw [args 2 (by decide) (by decide)]
    cases kind <;> rfl
  have thread : s.regs 27 = r 27 := by
    rw [args 27 (by decide) (by decide)]
    cases kind <;> rfl
  have site := ready s pc mem rsp thread back
  have run := site.run pc (by rw [back]; exact aligned kind)
  obtain ⟨before, ⟨base, u, out⟩, steps, _, last,
    ⟨backPC, ptr, regs, cursor, _⟩, same, _⟩ := run
  dsimp only at backPC ptr regs cursor same
  have next : base = link kind := backPC.trans back
  have keep : Keeps protect m out := mem ▸ same
  have saved : Retains (staged r m kind) u := by
    intro i lo lt ne
    have eq := regs i (by omega) lt ne
    rw [eq, put_apply]
    simp only [ne, ↓reduceIte]
    exact args i (by omega) (by omega)
  have data := words saved
  clear backPC
  subst base
  have stores := fill u out kind (keep.mapped code mapped)
    (by rw [ptr]; exact site.area.slots.apart code)
  rw [ptr, data] at stores
  have trace := (Through.native path).trans (steps.tail (.inl last))
  obtain ⟨preserved, logged⟩ := site.area.fill
    (xs := [incoming r kind, previous r m kind]) keep cursor
  refine ⟨_, trace.trans (Through.native stores), rfl, preserved, logged, saved⟩

end BtcLean.Impl.ISA.RV64.Next.Pair
