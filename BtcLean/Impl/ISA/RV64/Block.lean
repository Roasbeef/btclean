import BtcLean.Impl.ISA.RV64.Fetch
import BtcLean.Impl.Btcd.RiscV.Execution

/-!
  # Checked execution of a straight-line RV64 block

  Decoding follows the actual instruction lengths. It stops at control transfers,
  stores and requested join points. A store requires a new mapping proof before
  the next fetch. For the original Go return contract we distinguish the exact
  four-byte RET encoding from other jumps.

  Checked claims:
  * Discharging the continuation of a decoded block proves finite execution
    to a retired return on the memory-fetching machine.
  * The same block can stop at a specified intermediate state along a finite trace.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV

/-- A nonempty sequence with an explicit last operation. A return discharges
the postcondition directly. Any other exit requires another finite trace. -/
inductive Block where
  | next (op : Instruction) (width : Nat) (tail : Block)
  | exit (op : Instruction) (width : Nat)
  | ret (op : Instruction) (width : Nat)
  deriving Lean.ToExpr

private def linear : Instruction → Bool
  | .sb .. | .sh .. | .sw .. | .sd .. | .beq .. | .bne .. | .bltu ..
  | .blt .. | .bge .. | .bgeu .. | .jal .. | .jalr .. => false
  | _ => true

private theorem fallthrough {op : Instruction} (h : linear op = true) (s : State) (n : Nat) :
    (execute op n s).pc = s.pc + BitVec.ofNat 64 n ∧ (execute op n s).mem = s.mem := by
  cases op <;> first | exact ⟨rfl, rfl⟩ | contradiction

/-- Read a nonempty block from the image. Fuel bounds decoding work only.
Running out of fuel without reaching a boundary rejects the block. -/
def decodeBlock (code : Array (BitVec 8)) (joins : List Nat) (off : Nat) :
    Nat → Option Block
  | 0 => none
  | fuel + 1 =>
    match decodeAt code off with
    | none => none
    | some (op, n) =>
      if linear op && !joins.contains (off + n) then
        (decodeBlock code joins (off + n) fuel).map (.next op n)
      else if off + 4 ≤ code.size ∧ imageWord code off 4 = 0x8067 then
        some (.ret op n)
      else some (.exit op n)

/-- The remaining proof obligation after symbolic execution of a block. -/
def Block.pre (follow finish : State → Prop) (s : State) : Block → Prop
  | .next op n tail => tail.pre follow finish (execute op n s)
  | .exit op n => follow (execute op n s)
  | .ret op n => finish (execute op n s)

private theorem through_block
    {follow finish : State → Prop}
    (advanceStep : ∀ {s t}, step s = some t → follow t → follow s)
    (retire : ∀ {s t}, step s = some t → readLE s.mem s.pc 4 = 0x8067 → finish t → follow s)
    {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word}
    (ok : b.pre follow finish ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    follow ⟨base + BitVec.ofNat 64 off, r, m⟩ := by
  induction fuel generalizing off b r with
  | zero => contradiction
  | succ k ih =>
    rw [decodeBlock] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have first := step_of_decodeAt mapped fits h r
      simp only [h] at decoded
      split at decoded
      · rename_i cont
        obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
        subst b
        apply advanceStep first
        simp only [Block.pre] at ok
        have lin := (Bool.and_eq_true _ _).mp cont |>.1
        obtain ⟨pc, mem⟩ := fallthrough lin (⟨base + BitVec.ofNat 64 off, r, m⟩ : State) n
        cases he : execute op n ⟨base + BitVec.ofNat 64 off, r, m⟩ with
        | mk p regs mem' =>
          rw [he] at pc mem ok
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at pc
          change mem' = m at mem
          change p = _ at pc
          subst p mem'
          exact ih _ _ rest ok
      · split at decoded
        · rename_i ret
          cases Option.some.inj decoded
          refine retire first ?_ ok
          apply BitVec.eq_of_toNat_eq
          rw [read_image mapped fits off 4 ret.1]
          exact ret.2
        · cases Option.some.inj decoded
          exact advanceStep first ok

/-- A successful image decode and its symbolic continuation give an execution
through the exact return instruction, with every fetch from machine memory. -/
theorem finishes_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word} {post : State → Prop}
    (ok : b.pre (fun s => Finishes s post) post ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    Finishes ⟨base + BitVec.ofNat 64 off, r, m⟩ post :=
  through_block (fun h tail => advance h tail) (fun h ret tail => retireReturn h ret tail)
    mapped joins off fuel b decoded fits ok

/-- An intermediate continuation gives a finite trace to the requested cut point. -/
theorem arrives_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Text.Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b) (fits : code.size ≤ 2 ^ 64)
    {r : Nat → Word} {post : State → Prop}
    (ok : b.pre (fun s => Arrives s post) (fun s => Arrives s post)
       ⟨base + BitVec.ofNat 64 off, r, m⟩) :
    Arrives ⟨base + BitVec.ofNat 64 off, r, m⟩ post :=
  through_block (fun h tail => Arrives.head h tail) (fun h _ tail => Arrives.head h tail)
    mapped joins off fuel b decoded fits ok

end BtcLean.Impl.ISA.RV64
