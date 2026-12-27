import BtcLean.Impl.ISA.LoopHeadless
import BtcLean.Impl.ISA.RV64.WitnessStartAsk
import BtcLean.Impl.ISA.X86.GoNew

/-!
  # The main stack of a long witness on RV64

  setStack puts the items of the witness on the main stack. For more than 1,003 items the table
  of the stack moves.

  Checked claims:
  * `Restocked.spends`: the change with the rest of verifyWitnessProgram.
  * `Restocked.next`: the facts survive the rest of verifyWitnessProgram.
  * `Restocked.program`: the words of the witness program have not changed.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Handler (home)
open BtcLean.Impl.ISA.Loop (headless)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86 (New)

/-- The call as seen after setStack. The memory is `m`, and the main stack has a table of `rows`
rows at `main`. The set `J` has the new inputs. -/
def Ask.moved (A : Ask) (J : Word → Prop) (m : Memory) (main : Word) (rows : Nat) : Ask :=
  { A with
    G := { A.G with I := fun x => A.G.I x ∨ J x, start := m, main := main, rows := rows } }

/-- The change of the memory since the call of verifyWitnessProgram. The header of the main stack
may be new. -/
structure Restocked (A : Ask) (J : Word → Prop) (cost : Nat) (main : Word) (rows : Nat)
    (m : Memory) : Prop where
  /-- The change. -/
  spent : GoSpent A.G.H (A.f + word 384)
    ((A.f + word 392, 32) :: (A.G.vm + 288, 24) :: A.rs) cost A.G.start m
  /-- The first inputs outside the header have their values. -/
  same : ∀ x, headless A.G.vm A.G.I x → m x = A.G.start x
  /-- A new input was free at the entry, or it lies in a range that the function writes
  itself. -/
  fresh : ∀ x, J x → ¬A.G.H.live A.G.start x ∨ ∃ r ∈ A.own, Hits r x
  /-- It is in use now. -/
  live : ∀ x, J x → A.G.H.live m x
  /-- The header. -/
  header : readLE m (A.G.vm + 288) 8 = main ∧ readLE m (A.G.vm + 304) 8 = word rows
  /-- The table is the old one, or it is new. -/
  place : main = A.G.main ∧ rows = A.G.rows ∨ New A.G.p A.G.H main (24 * rows) A.G.start m
  /-- It is aligned. -/
  lined : main.toNat % 8 = 0
  /-- No new input lies in it. -/
  apart : ∀ x, J x → ¬Hits (main, 24 * rows) x
  /-- Its size. -/
  wide : 1003 ≤ rows ∧ rows < 2 ^ 30

variable {A : Ask} {J : Word → Prop} {cost more rows : Nat} {main : Word} {m heap : Memory}

/-- After setStack the function writes only its frame. -/
theorem Restocked.spends (h : Restocked A J cost main rows m)
    (s : GoSpent A.G.H (A.f + word 384)
      ((A.f + word 392, 32) :: (A.moved J m main rows).rs) more m heap) :
    GoSpent A.G.H (A.f + word 384) ((A.f + word 392, 32) :: (A.G.vm + 288, 24) :: A.rs)
      (cost + more) A.G.start heap := by
  refine ⟨h.spent.grown.trans s.grown, fun x safe off => ?_⟩
  refine (s.kept x (safe.grown h.spent.grown) fun r mem => ?_).trans (h.spent.kept x safe off)
  rcases List.mem_cons.mp mem with rfl | mem
  · exact off _ (.head _)
  rcases List.mem_append.mp mem with mem | mem
  · exact off r (.tail _ (.tail _ (List.mem_append_left _ mem)))
  simp only [home, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · exact off _ (.tail _ (.tail _ (List.mem_append_right _ (.head _))))
  rcases h.place with ⟨rfl, rfl⟩ | new
  · exact off _ (.tail _ (.tail _ (List.mem_append_right _ (.tail _ (.head _)))))
  · refine Nat.le_of_not_lt fun hit => ?_
    obtain ⟨i, lt, rfl⟩ := Hits.offset (r := (main, 24 * rows)) hit
    exact new.free i lt safe.live

/-- The facts survive the rest of the function. -/
theorem Restocked.next (h : Restocked A J cost main rows m)
    (fixed : Span A.G.I (A.G.vm + 288) 8 ∧ Span A.G.I (A.G.vm + 304) 24)
    (s : GoSpent A.G.H (A.f + word 384)
      ((A.f + word 392, 32) :: (A.moved J m main rows).rs) more m heap)
    (keep : ∀ x, A.G.I x ∨ J x → heap x = m x) : Restocked A J (cost + more) main rows heap where
  spent := h.spends s
  same x mem := (keep x (.inl mem.1)).trans (h.same x mem)
  fresh := h.fresh
  live x new := s.grown.live x (h.live x new)
  header := by
    have one := Taproot.read_kept (heap := heap) (m := m) (fun x mem => keep x (.inl mem)) fixed.1
    have two := Taproot.read_kept (heap := heap) (m := m) (fun x mem => keep x (.inl mem))
      (fixed.2.field 0 8 (by decide))
    rw [show A.G.vm + 304 + BitVec.ofNat 64 0 = A.G.vm + 304 from BitVec.add_zero _] at two
    exact ⟨one.trans h.header.1, two.trans h.header.2⟩
  place := h.place.imp_right fun new =>
    ⟨new.read, new.write, new.free, fun i lt => s.grown.live _ (new.live i lt)⟩
  lined := h.lined
  apart := h.apart
  wide := h.wide

/-- A smaller price. -/
theorem Restocked.raise (h : Restocked A J cost main rows m) (le : cost ≤ more) :
    Restocked A J more main rows m := { h with spent := h.spent.wider (fun _ mem => mem) le }

/-- The words of the witness program have not changed. -/
theorem Restocked.program (h : Restocked A J cost main rows m)
    (fields : GoOwned A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩ A.G.I (A.G.vm + 384) 32
      A.G.start ∧ ∀ r ∈ A.rs, Apart r (A.G.vm + 384, 32))
    (frame : StackArea.Held A.G.p A.G.H ⟨A.f + word 384, 384 + A.d, 48⟩)
    (small : A.G.vm.toNat + 440 ≤ 2 ^ 64) {off k : Nat} (fits : off + k ≤ 32) :
    readLE m (A.G.vm + 384 + word off) k = readLE A.G.start (A.G.vm + 384 + word off) k := by
  have same : ∀ x, Hits (A.G.vm + 384, 32) x → m x = A.G.start x := fun x hit => by
    obtain ⟨i, lt, rfl⟩ := hit.offset
    refine h.spent.kept _ (fields.1.safe.2 i lt) fun r mem => ?_
    rcases List.mem_cons.mp mem with rfl | mem
    · have := frame.off_high (off := 8) (n := 32) (fields.1.off.2 i lt) (by dsimp only; omega)
      rwa [show A.f + word 384 + word 8 = A.f + word 392 from BitVec.add_assoc _ _ _] at this
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_of_not_lt fun other => Loop.field_apart (vm := A.G.vm) small 288 24 384 32
        (by decide) (by decide) _ other hit
    · exact Nat.le_of_not_lt fun other => fields.2 r mem _ other hit
  have span : Span (fun x => Hits (A.G.vm + 384, 32) x) (A.G.vm + 384) 32 :=
    ⟨fields.1.read.1, fun i lt => hits_offset lt⟩
  exact Taproot.read_kept same (span.field off k fits)

end BtcLean.Impl.ISA.RV64.WitnessStart
