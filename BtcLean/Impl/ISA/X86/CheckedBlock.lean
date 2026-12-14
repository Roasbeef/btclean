import BtcLean.Impl.ISA.X86.Access
import BtcLean.Impl.ISA.Need

/-!
  # Permission checks in the x86-64 block rule

  The block decoder determines which operands need memory. The executor
  collects their permissions before each operation. It checks the last
  return target explicitly. Each other target is canonical because it
  starts the following checked instruction.

  Checked claims:
  * The same decoded blocks prove the original functional theorem with
    no permission map and a checked return given a concrete map.
  * Both modes can stop at an intermediate continuation such as a helper call.
    Checked paths require a canonical PC even for the empty trace.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions)

/-- A common statement for the original and permission-checked proofs. -/
def RunToRet (mode : Option Permissions) (s : State) (post : State → Prop) : Prop :=
  match mode with
  | none => Finishes s post
  | some p => Returns p s post

/-- Require the decoded operands at the current state. Take the
control flow and next state only from executing the decoded instruction. -/
def Block.accessPre (mode : Option Permissions) (work post : State → Prop)
    (s : State) : Block → Prop
  | .ret => Need mode (fun p => Allowed p s 1 .ret) ∧
    requireStep (execute .ret 1 s) (fun t => Need mode (fun _ => t.pc.toNat < 2 ^ 47) ∧ post t)
  | .exit op n => Need mode (fun p => Allowed p s n op) ∧
    requireStep (execute op n s) work
  | .next op n tail => Need mode (fun p => Allowed p s n op) ∧
    requireStep (execute op n s) fun t =>
      t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ tail.accessPre mode work post t

/-- An ordinary return proof uses the same return obligation at each exit. -/
def Block.checkedPre (mode : Option Permissions) (post : State → Prop) (s : State) (b : Block) :
    Prop :=
  b.accessPre mode (fun t => RunToRet mode t post) post s

/-- A finite checked trace starts at a canonical PC and reaches a continuation. -/
def CheckedArrives (p : Permissions) (s : State) (post : State → Prop) : Prop :=
  s.pc.toNat < 2 ^ 47 ∧ ∃ t, CheckedTrace p s t ∧ post t

/-- An intermediate path checks every access and the initial PC
when the caller supplies a permission map. -/
def ArrivesWith (mode : Option Permissions) (s : State) (post : State → Prop) : Prop :=
  match mode with
  | none => Arrives s post
  | some p => CheckedArrives p s post

/-- An empty path preserves a postcondition at its initial PC. -/
theorem ArrivesWith.refl {mode : Option Permissions} {s : State} {post : State → Prop}
    (pc : Need mode (fun _ => s.pc.toNat < 2 ^ 47)) (done : post s) :
    ArrivesWith mode s post := by
  cases mode with
  | none => exact ⟨s, .refl, done⟩
  | some p => exact ⟨pc p rfl, s, .refl, done⟩

/-- Weakening the postcondition preserves the path and its access checks. -/
theorem ArrivesWith.mono {mode : Option Permissions} {s : State} {post out : State → Prop}
    (run : ArrivesWith mode s post) (imp : ∀ t, post t → out t) :
    ArrivesWith mode s out := by
  cases mode with
  | none =>
    obtain ⟨t, path, h⟩ := run
    exact ⟨t, path, imp t h⟩
  | some p =>
    obtain ⟨pc, t, path, h⟩ := run
    exact ⟨pc, t, path, imp t h⟩

private theorem plain {s : State} {work post finish : State → Prop} {b : Block}
    (retire : ∀ t, post t → finish t)
    (ok : b.accessPre none work post s) : b.pre work finish s := by
  induction b generalizing s with
  | ret => exact retire _ ok.2.2
  | exit => exact ok.2
  | next op n tail ih =>
    rw [Block.pre]
    have step := ok.2
    cases h : execute op n s with
    | none => rw [h] at step; exact step
    | some t =>
      rw [h] at step
      exact ⟨step.1, step.2.1, ih step.2.2⟩

private theorem unpack {res : Option State} {k : State → Prop}
    (h : requireStep res k) : ∃ t, res = some t ∧ k t := by
  cases res with
  | none => contradiction
  | some t => exact ⟨t, rfl, h⟩

private theorem checked {p : Permissions} {work post : State → Prop}
    (start : ∀ {s}, work s → s.pc.toNat < 2 ^ 47)
    (prepend : ∀ {s t}, CheckedStep p s t → work t → work s)
    (retired : ∀ {s t}, firstDecode (parcels s.mem s.pc) 15 = some (.ret, 1) →
      CheckedStep p s t → post t → work s)
    {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {r : Nat → Word} {f : Flags} {fs : Word}
    (ex : UserSpan p.executable base code.size)
    (ok : b.accessPre (some p) work post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    work ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ := by
  induction fuel generalizing off b r f fs with
  | zero => contradiction
  | succ k ih =>
    rw [decodeBlock] at decoded
    cases h : decodeAt code off with
    | none => simp only [h] at decoded; contradiction
    | some pair =>
      obtain ⟨op, n⟩ := pair
      simp only [h] at decoded
      split at decoded
      · rename_i ret
        obtain ⟨rfl, rfl⟩ := ret
        cases Option.some.inj decoded
        rw [Block.accessPre] at ok
        obtain ⟨t, effect, pc, done⟩ := unpack ok.2
        exact retired (fetch_of_decodeAt mapped h)
          (checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect (pc _ rfl)) done
      · split at decoded
        · cases Option.some.inj decoded
          rw [Block.accessPre] at ok
          obtain ⟨t, effect, done⟩ := unpack ok.2
          have first := checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect (start done)
          exact prepend first done
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [Block.accessPre] at ok
          obtain ⟨⟨pc, regs, flags, mem, fs'⟩, effect, hp, hm, remaining⟩ := unpack ok.2
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          have done := ih _ _ rest remaining
          have first := checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect (start done)
          exact prepend first done

/-- A checked block establishes either return theorem. For a concrete
map the image, each data operand and the final return target are checked. -/
theorem returns_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {mode : Option Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ex : Need mode (fun p => UserSpan p.executable base code.size))
    (ok : b.checkedPre mode post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    RunToRet mode ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  cases mode with
  | none => exact finishes_block mapped joins off fuel b decoded (plain (fun _ h => h) ok)
  | some p =>
    exact checked (work := fun s => Returns p s post) (fun h => h.pc)
      (fun step => Returns.prepend (.single step))
      (fun {s t} ret step done => ⟨s, t, .refl, ret, step, done⟩)
      mapped joins off fuel b decoded (ex p rfl) ok

/-- A checked intermediate block includes canonical transfer targets and
all data and fetch permissions up to the continuation. -/
theorem checked_arrives_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {p : Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ex : UserSpan p.executable base code.size)
    (ok : b.accessPre (some p) (fun t => CheckedArrives p t post) post
      ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    CheckedArrives p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  refine checked (p := p) (work := fun s => CheckedArrives p s post) (fun h => h.1)
    ?_ ?_ mapped joins off fuel b decoded ex ok
  · rintro s t step ⟨_, u, path, done⟩
    exact ⟨step.pc, u, path.head step, done⟩
  · exact fun {_ t} _ step done => ⟨step.pc, t, .single step, done⟩

/-- A decoded block reaches the same intermediate continuation in either
mode. A supplied map checks fetches, data operands and control transfers. -/
theorem arrivesWith_block {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {mode : Option Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ex : Need mode (fun p => UserSpan p.executable base code.size))
    (ok : b.accessPre mode (fun t => ArrivesWith mode t post) post
      ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    ArrivesWith mode ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
  cases mode with
  | none =>
    exact arrives_block mapped joins off fuel b decoded
      (plain (fun t h => ⟨t, .refl, h⟩) ok)
  | some p => exact checked_arrives_block mapped joins off fuel b decoded (ex p rfl) ok

end BtcLean.Impl.ISA.X86
