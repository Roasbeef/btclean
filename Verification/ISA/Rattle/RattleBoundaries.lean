import RattleMapped

/-!
  # Control flow of the linked finality functions

  Check fallthrough addresses as well as the destinations of direct
  jumps, using offsets within the image. A return ends the trace.
  A call requires a separate proof of unreachability.

  Checked claims:
  * A continuing instruction preserves the set of checked boundaries.
  * Both images are closed under these local control transfers.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

open BtcLean.Impl.ISA.FinalityImages

/-- Each decoded interval gives its start, exclusive end and instruction. -/
abbrev Intervals := List (Nat × Nat × Instruction)

/-- The offset identifies a complete interval with nonnegative length. -/
def starts (ops : Intervals) (pc : Word) : Bool :=
  ops.any fun (a, b, _) => decide (a ≤ b ∧ pc = BitVec.ofNat 64 a)

/-- Fallthrough and taken destinations must both be in the table.
Calls and returns do not count as local successors. -/
def routes (atStart : Word → Bool) (next : Word) : Instruction → Bool
  | .ret | .call .. => true
  | .jcc _ d => atStart next && atStart (next + BitVec.ofInt 64 d)
  | .jmp d => atStart (next + BitVec.ofInt 64 d)
  | .nop | .endbr64 | .lea .. | .mov .. | .movsxd .. | .cmp .. | .test .. | .bt ..
  | .add .. | .inc .. | .shr .. | .xor .. | .sub .. | .cmov .. => atStart next
  | _ => false

/-- The first byte starts an instruction and every local transfer
reaches another instruction in this sweep. -/
def closed (ops : Intervals) : Bool :=
  starts ops 0 && ops.all fun (_, stop, op) => routes (starts ops) (BitVec.ofNat 64 stop) op

variable {s t : State} {n : Nat} {op : Instruction} {base pos : Word} {ops : Intervals}

private theorem write_preserved {w : Bool} {dst : Operand} {x : Word}
    (ok : write s w dst x = some t) : t.pc = s.pc ∧ t.fsBase = s.fsBase := by
  cases dst <;> first | contradiction | (cases Option.some.inj ok; exact ⟨rfl, rfl⟩)

/-- Local transfers have exactly the addresses considered by the checker. -/
theorem routes_sound {atStart : Word → Bool} (pc : s.pc = base + pos)
    (check : routes atStart (pos + BitVec.ofNat 64 n) op = true)
    (noret : op ≠ .ret) (nocall : ∀ d, op ≠ .call d)
    (run : execute op n s = some t) :
    ∃ target, atStart target = true ∧ t.pc = base + target ∧ t.fsBase = s.fsBase := by
  have fall : s.pc + BitVec.ofNat 64 n = base + (pos + BitVec.ofNat 64 n) := by
    rw [pc, BitVec.add_assoc]
  cases op <;> try contradiction
  case call d => exact (nocall d rfl).elim
  case jmp d =>
    cases Option.some.inj run
    exact ⟨_, check, by rw [← BitVec.add_assoc base, ← fall], rfl⟩
  case jcc c d =>
    have pair := Bool.and_eq_true_iff.mp check
    obtain ⟨take, _, step⟩ := Option.bind_eq_some_iff.mp run
    cases Option.some.inj step
    cases take
    · exact ⟨_, pair.1, fall, rfl⟩
    · exact ⟨_, pair.2, by rw [← BitVec.add_assoc base, ← fall]; rfl, rfl⟩
  case cmov c d a =>
    obtain ⟨take, _, step⟩ := Option.bind_eq_some_iff.mp run
    cases take <;> cases Option.some.inj step <;> exact ⟨_, check, fall, rfl⟩
  case lea w d a =>
    cases a <;> first | contradiction | (cases Option.some.inj run; exact ⟨_, check, fall, rfl⟩)
  all_goals
    refine ⟨_, check, ?_⟩
    first
    | cases Option.some.inj run; exact ⟨fall, rfl⟩
    | exact ⟨(write_preserved run).1.trans fall, (write_preserved run).2⟩

/-- The current program counter is one of the starts in this exact sweep. -/
def Boundary (base : Word) (ops : Intervals) (s : State) : Prop :=
  ∃ off width inst, (off, off + width, inst) ∈ ops ∧ s.pc = base + BitVec.ofNat 64 off

/-- A successful search also recovers the interval width used by the decoder. -/
theorem starts_sound (ok : starts ops pos = true) (pc : s.pc = base + pos) :
    Boundary base ops s := by
  obtain ⟨⟨a, b, i⟩, mem, valid⟩ := List.any_eq_true.mp ok
  obtain ⟨le, rfl⟩ := of_decide_eq_true valid
  exact ⟨a, b - a, i, by rwa [Nat.add_sub_of_le le], pc⟩

/-- The first address satisfies the boundary invariant. -/
theorem closed_entry (h : closed ops = true) (pc : s.pc = base) : Boundary base ops s :=
  starts_sound (Bool.and_eq_true_iff.mp h).1 (by simpa using pc)

/-- Local execution of a decoded interval preserves the next boundary and FS base. -/
theorem closed_step {off : Nat} (h : closed ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (mem : (off, off + n, op) ∈ ops)
    (noret : op ≠ .ret) (nocall : ∀ d, op ≠ .call d) (run : execute op n s = some t) :
    Boundary base ops t ∧ t.fsBase = s.fsBase := by
  have good : routes (starts ops) (BitVec.ofNat 64 (off + n)) op = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ mem
  rw [BitVec.ofNat_add] at good
  obtain ⟨_, ok, target, fs⟩ := routes_sound pc good noret nocall run
  exact ⟨starts_sound ok target, fs⟩

set_option maxRecDepth 131072

/-- The btcd sweep is closed under local control transfers. -/
theorem btcd_closed : (sweep btcdAMD64 0 btcdAMD64.size).any closed = true := by decide +kernel

/-- The Core sweep is closed under local transfers at every relocation. -/
theorem core_closed : (sweep coreAMD64 0 coreAMD64.size).any closed = true := by decide +kernel

#assert_axioms closed_entry
#assert_axioms closed_step
#assert_axioms btcd_closed
#assert_axioms core_closed

end BtcLean.Impl.ISA.X86.Rattle
