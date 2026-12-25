import BtcLean.Impl.ISA.X86.LoopArrival
import BtcLean.Impl.ISA.X86.LoopHeadless

/-!
  # The inputs of Execute after NewEngine on x86-64

  Checked claims:
  * Execute's inputs are the older inputs, the list of scripts and the fixed words of the engine.
  * The facts about a spend also hold without the header of the main stack.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.RV64 (Permissions Span)

/-- The set `K` has the older inputs `I`, the list of scripts, the transaction and the pointer to
the cached hashes. The engine is at `vm` and the list is at `pair`. -/
structure Covers (vm pair : Word) (I K : Word → Prop) : Prop where
  /-- The older inputs. -/
  old : ∀ x, I x → K x
  /-- The list of scripts. -/
  list : ∀ x, Hits (pair, 48) x → K x
  /-- The first words of the engine, with the transaction. -/
  first : ∀ x, Hits (vm, 128) x → K x
  /-- The pointer to the cached hashes. -/
  cache : ∀ x, Hits (vm + 416, 8) x → K x

variable {p : Permissions} {H : GoHeap} {a : StackArea} {g vm pair main alt : Word}
  {I J : Word → Prop} {m : Memory}

/-- The inputs of Execute. -/
theorem taken_covers (wide : ∀ x, I x → J x) : Covers vm pair I (taken vm pair J) where
  old x mem := .inl (wide x mem)
  list _ hit := .inr (.inl hit)
  first _ hit := .inr (.inr ⟨_, .head _, hit⟩)
  cache _ hit := .inr (.inr ⟨(vm + 416, 8), by simp [fixedWords], hit⟩)

private theorem header_part : Part (vm + 288, 24) (vm, 440) :=
  Part.at_ (s := (vm, 440)) 288 24 (show 288 + 24 ≤ 440 by decide)

private theorem apart_header {o : Word} {n : Nat} (away : SlotsApart (o, n) (288, 24)) {x : Word}
    (hit : Hits (vm + o, n) x) : ¬Hits (vm + 288, 24) x := fun other =>
  away.spots x hit other

/-- The same inputs without the header of the main stack. -/
theorem headless_covers (arrival : Arrival p H a g J vm pair main alt m)
    (separate : Separate vm pair main alt) (wide : ∀ x, I x → J x) :
    Covers vm pair I (headless vm (taken vm pair J)) := by
  have whole := taken_covers (vm := vm) (pair := pair) wide
  simp only [Separate, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at separate
  exact {
    old := fun x mem => ⟨whole.old x mem, fun hit =>
      Nat.not_lt.mpr (arrival.engine.apart x (wide x mem)) (header_part x hit)⟩
    list := fun x hit => ⟨whole.list x hit, fun other =>
      separate.1.1 x (header_part x other) hit⟩
    first := fun x hit => ⟨whole.first x hit, apart_header (o := 0) (n := 128) (by decide)
      (by rwa [show vm + (0 : Word) = vm from BitVec.add_zero vm])⟩
    cache := fun x hit => ⟨whole.cache x hit, apart_header (by decide) hit⟩ }

/-- The bound of the stack in the goroutine is no part of the header. -/
theorem guard_headless (arrival : Arrival p H a g J vm pair main alt m) :
    Span (headless vm (taken vm pair J)) (g + 16) 8 :=
  arrival.frame.guard.2.2.mono fun x mem => ⟨.inl mem, fun hit =>
    Nat.not_lt.mpr (arrival.engine.apart x mem) (header_part x hit)⟩

/-- Without the header all these are still inputs of Execute. -/
theorem covers_whole {K : Word → Prop} (h : Covers vm pair I K) (sub : ∀ x, K x → J x) :
    Covers vm pair I J :=
  ⟨fun x mem => sub x (h.old x mem), fun x hit => sub x (h.list x hit),
    fun x hit => sub x (h.first x hit), fun x hit => sub x (h.cache x hit)⟩

end BtcLean.Impl.ISA.X86.Loop
