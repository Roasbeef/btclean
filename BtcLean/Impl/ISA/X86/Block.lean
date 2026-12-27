import BtcLean.Impl.ISA.X86.Machine

/-!
  # Automatic long-mode block execution

  A block ends at a control transfer, a memory write or a designated join.
  Its precondition checks fallthrough and memory preservation at each interior
  step. Any failed operation, including reading an untracked flag, gives False.

  Checked claims:
  * A successful block decode with a proved continuation gives a finite
    machine trace ending with a fetched RET or at a chosen join point.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)

/-- A finite, possibly empty sequence of successful steps. -/
abbrev Reaches := Relation.ReflTransGen (fun s t => step s = some t)

/-- The machine can reach a state satisfying the continuation. -/
def Arrives (s : State) (post : State → Prop) : Prop := ∃ t, Reaches s t ∧ post t

/-- Prepending a checked step preserves reachability. -/
theorem Arrives.head {s t : State} {post : State → Prop} (h : step s = some t)
    (tail : Arrives t post) : Arrives s post := by
  obtain ⟨last, path, ok⟩ := tail
  exact ⟨last, path.head h, ok⟩

/-- A finite trace ends by retiring RET from the actual stack. -/
def Finishes (s : State) (post : State → Prop) : Prop :=
  ∃ before after, Reaches s before ∧
    firstDecode (parcels before.mem before.pc) 15 = some (.ret, 1) ∧
    step before = some after ∧ post after

/-- Prepending a successful instruction preserves a finite return. -/
theorem Finishes.head {s t : State} {post : State → Prop} (h : step s = some t)
    (tail : Finishes t post) : Finishes s post := by
  obtain ⟨before, after, path, ok⟩ := tail
  exact ⟨before, after, path.head h, ok⟩

/-- A nonempty sequence ending in a one-byte RET or an ordinary block exit. -/
inductive Block where
  | next (op : Instruction) (width : Nat) (tail : Block)
  | exit (op : Instruction) (width : Nat)
  | ret
  deriving Lean.ToExpr

private def boundary : Instruction → Bool
  | .jcc .. | .jmp .. | .jmpReg .. | .jmpMem .. | .call .. | .callTable | .callRcx | .ret => true
  | .movqStack .. | .callReg .. | .callSlot .. => true
  | .pushImm .. | .movqStore .. | .movhps .. | .repStosd => true
  | .repStosq | .repMovsq | .pushFrame .. | .pushRbx .. => true
  | .push .. | .movups .. | .movaps .. | .storeWord .. | .storeByte .. | .storeImmByte ..
  | .storeImmWord .. | .lockByte .. | .borStore .. | .addImmByte .. => true
  | .setcc _ d | .mov _ d _ | .add _ d _ | .sub _ d _ | .xor _ d _ | .band _ d _
  | .inc _ d | .dec _ d | .neg _ d | .shl d _ | .shr d _ | .sar d _ =>
    match d with
    | .mem .. | .rip .. => true
    | _ => false
  | _ => false

/-- Follow the decoder's instruction boundaries until the next control
transfer, memory write or join. Exhausting the budget gives no block. -/
def decodeBlock (code : Array (BitVec 8)) (joins : List Nat) (off : Nat) :
    Nat → Option Block
  | 0 => none
  | fuel + 1 =>
    match decodeAt code off with
    | none => none
    | some (op, n) =>
      if op = .ret ∧ n = 1 then some .ret
      else if boundary op || joins.contains (off + n) then some (.exit op n)
      else (decodeBlock code joins (off + n) fuel).map (.next op n)

/-- The obligation left by an execution result. Failure cannot prove a postcondition. -/
def requireStep (out : Option State) (k : State → Prop) : Prop :=
  match out with
  | some s => k s
  | none => False

/-- The symbolic continuation checks all interior PCs and memories and
distinguishes ordinary exits from a retired return. -/
def Block.pre (follow finish : State → Prop) (s : State) : Block → Prop
  | .ret => requireStep (execute .ret 1 s) finish
  | .exit op n => requireStep (execute op n s) follow
  | .next op n tail => requireStep (execute op n s) fun t =>
    t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ tail.pre follow finish t

private theorem requireStep.out {res : Option State} {k : State → Prop}
    (h : requireStep res k) : ∃ t, res = some t ∧ k t := by
  cases res with
  | none => contradiction
  | some t => exact ⟨t, rfl, h⟩

private theorem through_block {follow finish : State → Prop}
    (advance : ∀ {s t}, step s = some t → follow t → follow s)
    (retire : ∀ {s t : State}, firstDecode (parcels s.mem s.pc) 15 = some (.ret, 1) →
      step s = some t → finish t → follow s)
    {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {r : Nat → Word} {f : Flags} {fs : Word}
    (ok : b.pre follow finish ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    follow ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ := by
  induction fuel generalizing off b r f fs with
  | zero => contradiction
  | succ k ih =>
    rw [decodeBlock] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      have first := step_of_decodeAt mapped h r f fs
      simp only [h] at decoded
      split at decoded
      · rename_i ret
        obtain ⟨rfl, rfl⟩ := ret
        cases Option.some.inj decoded
        rw [Block.pre] at ok
        obtain ⟨t, eq, done⟩ := requireStep.out ok
        exact retire (fetch_of_decodeAt mapped h) (first.trans eq) done
      · split at decoded
        · cases Option.some.inj decoded
          rw [Block.pre] at ok
          obtain ⟨t, eq, done⟩ := requireStep.out ok
          exact advance (first.trans eq) done
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [Block.pre] at ok
          obtain ⟨⟨pc, regs, flags, mem, fs'⟩, he, hp, hm, remaining⟩ := requireStep.out ok
          apply advance (first.trans he)
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          exact ih _ _ rest remaining

/-- A proved block continuation yields a finite, memory-fetching machine execution
through a one-byte return. -/
theorem finishes_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ok : b.pre (fun s => Finishes s post) post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    Finishes ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post :=
  through_block Finishes.head (fun h e ok => ⟨_, _, .refl, h, e, ok⟩)
    mapped joins off fuel b decoded ok

/-- A proof at an intermediate PC yields a finite trace to the requested state. -/
theorem arrives_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ok : b.pre (fun s => Arrives s post) (fun s => Arrives s post)
      ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    Arrives ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post :=
  through_block Arrives.head (fun _ e => Arrives.head e) mapped joins off fuel b decoded ok

end BtcLean.Impl.ISA.X86
