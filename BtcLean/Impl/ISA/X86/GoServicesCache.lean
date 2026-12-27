import BtcLean.Impl.ISA.X86.GoServicesCalls
import BtcLean.Impl.ISA.X86.SigCacheTools

/-!
  # The example runtime serves btcd's signature cache on x86-64

  The signature cache of an engine is an object that goroutines share. Its
  methods call a lock and a map of the Go runtime, and they add to the counter
  of the readers with an atomic instruction. In the example runtime there is
  one goroutine, the lock is always free, and the map finds nothing and forgets
  every entry. A lookup and an assignment return the same place, which no
  routine relies on.

  Checked claims:
  * The library that serves all other calls of a spend also meets every
    contract that Exists and Add need, for every view of the heap, every
    stack allowance and every allowance of the heap.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigCache (CacheTools Slot)

variable {p : Permissions} {A : GoBump writerAssert} {H : GoHeap} {s : State} {d fee slots : Nat}
  {sc M first : Word} {f : Word × Array (BitVec 8)} {args : State → Prop}
  {result : State → State → Prop}

/-- Skip the cases of the runtime for other addresses. -/
local macro "serve_at" pc:term : tactic => `(tactic| (
  unfold next
  dsimp only
  rw [$pc:term]
  repeat rw [ite_eq_right (by decide)]))

/-- A reply that the library gives is an answer. -/
private theorem given {t : State} {post : State → Prop} (eq : next A s = t) (h : post t) :
    Answers (library A) s post := ⟨trivial, ⟨_, rfl⟩, fun _ same => by rwa [same, eq]⟩

/-- A function that returns one word and leaves the memory alone meets its
contract. -/
private theorem still (eq : ∀ s : State, s.pc = f.1 → next A s = ret s first 0 0 s.mem)
    (right : ∀ (I : Word → Prop) (start : Memory) (s : State),
      GoEnter p H d slots f.1 f.2 I start s → result s (ret s first 0 0 s.mem)) :
    Asks p (library A) H d fee slots f args result := fun I start s e _ _ =>
  given (eq s e.run.pc) ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, right I start s e⟩

/-- Such a reply spares all memory. -/
private theorem spared {rs : Word → List (Word × Nat)} (s : State) :
    Spares p H fee rs s (ret s first 0 0 s.mem) := GoEffect.refl.weaken (Nat.zero_le _)

/-- A byte at least `n + 8` bytes above `sp` lies at least `n` bytes above
`sp + 8`. -/
private theorem above {x sp : Word} {n : Nat} (h : n + 8 ≤ (x - sp).toNat) :
    n ≤ (x - (sp + 8)).toNat := by bv_omega

/-- The library meets every contract that Exists and Add need, if no routine
relies on the place that its map returns. -/
theorem cache_tools (slot : Slot p H slotAt) : CacheTools p (library A) H d fee sc M where
  enter s pc _ := given (by serve_at pc; rw [ite_eq_left (.inl rfl)]) (added_reply s)
  leave s pc _ := given (by serve_at pc; rw [ite_eq_left (.inr rfl)]) (added_reply s)
  wait := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s
  wake := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s
  lock := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s
  unlock := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s
  find _ _ := still (first := slotAt) (fun s pc => by serve_at pc; rw [ite_eq_left (.inl rfl)])
    fun _ _ s e =>
    ⟨spared s, slot.read, fun i lt => above (slot.far e.frame i lt),
      fun bad => (bad (by simp [ret])).elim⟩
  next _ _ s e _ _ := by
    have writes : Changes [(s.regs 4 + word 120, 8)] s.mem (storeLE 8 s.mem (s.regs 4 + 120) 0) :=
      .store (base := s.regs 4 + word 120) (off := 0) (List.mem_singleton_self _) (by decide)
        (BitVec.add_zero _).symm _ _
    have effect : GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + word 120, 8)] 0 s.mem
        (storeLE 8 s.mem (s.regs 4 + 120) 0) :=
      .changes writes fun x mine r one => by
        obtain rfl := List.mem_singleton.mp one
        exact e.frame.held.off_high (e.frame.held.records x mine)
          (show 120 + 8 ≤ 8 + SigCache.held by decide)
    refine given (t := ret s 0 0 0 (storeLE 8 s.mem (s.regs 4 + 120) 0))
      (by serve_at e.run.pc; rw [ite_eq_left rfl])
      ⟨⟨rfl, rfl, rfl, e.run.low, e.run.high⟩, ?_, fun bad => absurd ?_ bad⟩
    · refine (effect.mono fun r one => ?_).weaken (Nat.zero_le _)
      obtain rfl := List.mem_singleton.mp one
      exact ⟨_, .head _, 0, (BitVec.add_zero _).symm, show 0 + 8 ≤ 96 by decide⟩
    · exact BtcLean.Impl.Btcd.RiscV.readLE_store64 _ _ _
  delete := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s
  assign _ _ _ _ _ := still (first := slotAt)
    (fun s pc => by serve_at pc; rw [ite_eq_left (.inr rfl)])
    fun _ _ s _ => ⟨spared s, slot⟩
  barrier := still (fun s pc => by serve_at pc) fun _ _ s _ => spared s

end BtcLean.Impl.ISA.X86.Services
