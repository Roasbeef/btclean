import BtcLean.Impl.ISA.RV64.LoopCaller
import BtcLean.Impl.ISA.RV64.LoopEndNeeds
import BtcLean.Impl.ISA.RV64.ModelGiven

/-!
  # The example memory at the entry of btcd's Execute on RV64

  The theorems about the loop assume many facts about one memory. The memory of
  the example holds a transaction, two scripts and an engine for them, as the
  caller of Execute sees them.

  Checked claims:
  * This memory has every fact about the stack, the engine and the scripts that
    the loop needs. The engine may start at the input script or at the output
    script.
-/

namespace BtcLean.Impl.ISA.RV64.Model

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64.Loop
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script (SpendContext)

variable {b : Board} {ctx : SpendContext} {fee need depth spare : Nat} {link : Word}

/-- The objects of the loop. -/
def scenery (size : Nat) : Place where
  vm := spot 0
  main := spot 61
  alt := spot 3070
  table := spot 55
  count := 2
  index := 0
  text := 0xc000
  cap := size
  tap := 0

/-- The loop for the engine of the example. Its premises are the inputs with their
values at the call of Execute. -/
noncomputable def Board.job (b : Board) (ctx : SpendContext) (fee need : Nat) : Job where
  p := permissions
  H := arena.strict
  ctx := ⟨b.flags, .base, ctx.signatureChecker none none, b.scene.sig⟩
  pl := scenery b.scene.sig.length
  extra I m := ∀ x, granted x → I x ∧ m x = b.memory x
  steady _ _ _ _ h same x mem :=
    have old := h x mem
    ⟨(same x old.1).1, (same x old.1).2.trans old.2⟩
  fee := fee
  need := need

/-- The start of the first script. -/
def dawn (depth spare : Nat) : Turn := ⟨0, .initial [] 0, seat depth, thread, granted, 0, 0, spare⟩

/-- The registers at the call of Execute. -/
def regs (link : Word) (j : Nat) : Word :=
  if j = 1 then link else if j = 2 then old + word 40 else if j = 10 then spot 0
  else if j = 27 then thread else 0

/-- The machine at the call of Execute. -/
def Board.state (b : Board) (link : Word) : State := ⟨btcdRV64ExecuteBase, regs link, b.memory⟩

private theorem flag_low (flags : Script.Flags) :
    Spend.flagWord flags >>> (8 * (0 % 8)) &&& BitVec.ofNat 64 (2 ^ (8 * 4) - 1) =
      Spend.flagWord flags := by
  cases flags
  decide +revert +kernel

/-- The program may read and write the engine. -/
theorem engine_span :
    Span permissions.readable (spot 0) 440 ∧ Span permissions.writable (spot 0) 440 :=
  ⟨readable_from (by decide) (by decide), interval (by decide) fun _ down _ => down⟩

/-- The fixed words of the engine are inputs. -/
private theorem fixed_granted : ∀ r ∈ fixedWords (spot 0), Span granted r.1 r.2 := by
  intro r mem
  have at_ : (spot 0).toNat = 0x4000000 ∧ (spot 0 + 288).toNat = 0x4000120 ∧
      (spot 0 + 304).toNat = 0x4000130 ∧ (spot 0 + 336).toNat = 0x4000150 ∧
        (spot 0 + 432).toNat = 0x40001b0 ∧ (spot 0 + 416).toNat = 0x40001a0 := by decide
  simp only [fixedWords, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact interval (by dsimp only; omega) fun x lo hi => .inr (by dsimp only at lo hi; omega)

/-- The first script is one of the two. -/
theorem first_lt : b.first < 2 := by
  unfold Board.first
  cases b.late <;> decide

/-- Each script fills its slice. -/
theorem pair_cap {i : Nat} : (b.pair i).2.2 = (b.pair i).1.length := by
  unfold Board.pair
  split <;> rfl

/-- The engine of the example is at the start of its first script. -/
private theorem engine_ready (l : b.scene.Fits) :
    Engine permissions granted (Job.at_ (b.job ctx fee need) b.pair b.first).ctx
      (Job.at_ (b.job ctx fee need) b.pair b.first).pl b.memory := by
  have first := listed l b.first first_lt
  exact {
    lined := (by decide :
      (spot 0).toNat % 8 = 0 ∧ (spot 61).toNat % 8 = 0 ∧ (spot 3070).toNat % 8 = 0)
    read := engine_span.1
    write := engine_span.2
    fixed := fixed_granted
    flags := (congrArg (readLE _ · 4) (BitVec.add_zero _).symm).trans
      (memory_fixed (Spend.flagWord b.flags) 0 4 _ rfl (flag_low b.flags) (by decide) (by decide))
    wide := show 1003 ≤ 1003 ∧ 1003 + 1000 < 2 ^ 31 by decide
    main := ⟨memory_word (k := 36) (by decide), memory_word (k := 38) (by decide)⟩
    alt := ⟨memory_word (k := 40) (by decide), memory_word (k := 42) (by decide)⟩
    lax := ⟨memory_fixed 0 312 1 0 rfl (by decide) (by decide) (by decide),
      memory_fixed 0 344 1 0 rfl (by decide) (by decide) (by decide)⟩
    scripts := ⟨memory_word (k := 16) (by decide), memory_word (k := 17) (by decide)⟩
    index := ⟨memory_word (k := 19) (by decide), first_lt⟩
    record := first.record
    size := first.size
    code := first.code
    tap := memory_word (k := 53) (by decide) }

/-- The memory of the example holds the first state of the rule. -/
private theorem holds_first (l : b.scene.Fits) (small : depth ≤ 2 ^ 40) :
    Loop.Holds permissions arena.strict (seat depth) granted
      (Job.at_ (b.job ctx fee need) b.pair b.first).ctx
      (Job.at_ (b.job ctx fee need) b.pair b.first).pl 0 0 (.initial [] 0) b.memory where
  owned := by
    intro r mem
    change r ∈ cells (scenery 0) 0 0 .base at mem
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact none_owned
      | exact seat_owned small (by decide) (by decide) (by decide)
  apart := by
    change (cells (scenery 0) 0 0 .base).Pairwise BtcLean.Impl.ISA.Apart
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true, false_imp_iff, implies_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      exact split (by decide) (by decide) (by decide)
  «still» := by
    intro r mem
    change r ∈ stillWords (spot 0) at mem
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;>
      exact seat_owned small (by decide) (by decide) (by decide)
  clear := by
    intro r one q two
    change r ∈ stillWords (spot 0) at one
    change q ∈ cells (scenery 0) 0 0 .base at two
    simp only [stillWords, List.mem_cons, List.not_mem_nil, or_false] at one
    simp only [cells, openWords, tapWords, List.cons_append, List.nil_append, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at two
    rcases one with rfl | rfl | rfl | rfl <;>
      rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact split (by decide) (by decide) (by decide)
  engine := engine_ready l
  stack := ⟨[], rfl, memory_word (k := 37) (by decide), Nat.zero_le _, trivial, by simp⟩
  altStack := ⟨[], rfl, memory_word (k := 41) (by decide), Nat.zero_le _, trivial, by simp⟩
  record := ⟨memory_word (k := 44) (by decide), memory_word (k := 45) (by decide),
    memory_word (k := 46) (by decide)⟩
  conditions := ⟨by decide, le_rfl, by decide, trivial⟩
  count := ⟨memory_word (k := 47) (by decide), by decide⟩
  separator := ⟨memory_word (k := 21) (by decide), Nat.zero_le _⟩
  tap := trivial

/-- The caller of the example has called Execute, and the loop can start. The
opcodes of the first script are pushes if the engine has a witness program. -/
theorem dawned (l : b.scene.Fits) (parses : Spend.Parses (b.pair b.first).1)
    (mode : b.prog = 0 ∨ ∀ t ∈ Script.Token.readAll (b.pair b.first).1, Bare t.opcode)
    (deep : need + 256 ≤ depth) (small : depth ≤ 2 ^ 40)
    (rich : (b.pair b.first).1.length * fee + spare ≤ 8 * (7 * 2 ^ 49 - 2 ^ 23 - 6070)) :
    Called (Job.at_ (b.job ctx fee need) b.pair b.first) (dawn depth spare) link
      (b.state link) where
  pc := rfl
  back := rfl
  stack := rfl
  thread := rfl
  self := rfl
  callback := memory_word (k := 54) (by decide)
  ready := {
    frame := seat_frame l small
    area := ⟨deep, (by decide : 16 ≤ 136)⟩
    holds := holds_first l small
    small := Nat.zero_le _
    token := ⟨⟨memory_word (k := 22) (by decide), memory_word (k := 23) (by decide),
      (memory_word (k := 24) (by decide)).trans (congrArg word pair_cap.symm),
      memory_fixed 0 204 4 0 rfl (by decide) (by decide) (by decide),
      memory_word (k := 31) (by decide)⟩, Nat.zero_le _⟩
    position := by
      refine ⟨?_, le_rfl⟩
      have := memory_fixed (b := b) 0xffffffff 208 4 0xffffffff rfl (by decide) (by decide)
        (by decide)
      refine (congrArg (fun v : Word => v.truncate 32 + 1) this).trans
        (by decide : (0xffffffff : Word).truncate 32 + 1 = BitVec.ofNat 32 0)
    nested := le_rfl
    parsed := parses
    parses := parses
    reaches := ⟨[], rfl⟩
    mode := fun t mem => ⟨rfl, mode.imp (fun none => (memory_word (k := 49) (by decide)).trans none)
      fun all => all t mem⟩
    extra := fun _ mem => ⟨mem, rfl⟩
    enough := by
      change _ ≤ arena.strict.room b.memory
      rw [memory_room, Job.hoard_other (by change Script.SigVersion.base ≠ _; decide)]
      exact rich }

end BtcLean.Impl.ISA.RV64.Model
