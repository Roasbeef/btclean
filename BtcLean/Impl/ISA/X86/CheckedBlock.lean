import BtcLean.Impl.ISA.X86.Access

/-!
  # Permission checks in the x86-64 block rule

  The block decoder determines which operands need memory. The executor
  collects their permissions before each operation. It checks the last
  return target explicitly. Each other target is canonical because it
  starts the following checked instruction.

  Checked claims:
  * The same decoded blocks prove the original functional theorem with
    no permission map and a checked return given a concrete map.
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

/-- A condition on the permission map, vacuous for the original model. -/
def Need (mode : Option Permissions) (condition : Permissions → Prop) : Prop :=
  ∀ p, mode = some p → condition p

/-- A register-only operand requires no permissions. -/
theorem Need.trivial (mode : Option Permissions) : Need mode (fun _ => True) ↔ True :=
  ⟨fun _ => .intro, fun _ _ _ => .intro⟩

/-- Both operand checks use the same permission map. -/
theorem Need.and (mode : Option Permissions) (a b : Permissions → Prop) :
    Need mode (fun p => a p ∧ b p) ↔ Need mode a ∧ Need mode b :=
  ⟨fun h => ⟨fun p hp => (h p hp).1, fun p hp => (h p hp).2⟩,
    fun h p hp => ⟨h.1 p hp, h.2 p hp⟩⟩

/-- A concrete map requires the actual permission check. -/
theorem Need.some {p : Permissions} {condition : Permissions → Prop} :
    Need (Option.some p) condition ↔ condition p := by
  exact ⟨fun h => h p rfl, fun h q eq => Option.some.inj eq ▸ h⟩

/-- Require the decoded operands at the current state. Take the
control flow and next state only from executing the decoded instruction. -/
def Block.checkedPre (mode : Option Permissions) (post : State → Prop)
    (s : State) : Block → Prop
  | .ret => Need mode (fun p => Allowed p s 1 .ret) ∧
    requireStep (execute .ret 1 s) (fun t => Need mode (fun _ => t.pc.toNat < 2 ^ 47) ∧ post t)
  | .exit op n => Need mode (fun p => Allowed p s n op) ∧
    requireStep (execute op n s) (fun t => RunToRet mode t post)
  | .next op n tail => Need mode (fun p => Allowed p s n op) ∧
    requireStep (execute op n s) fun t =>
      t.pc = s.pc + BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ tail.checkedPre mode post t

private theorem plain {s : State} {post : State → Prop} {b : Block}
    (ok : b.checkedPre none post s) : b.pre (fun t => Finishes t post) post s := by
  induction b generalizing s with
  | ret => exact ok.2.2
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

private theorem checked {base : Word} {code : Array (BitVec 8)} {m : Memory}
    (mapped : Mapped base code m) (joins : List Nat) (off fuel : Nat) (b : Block)
    (decoded : decodeBlock code joins off fuel = some b)
    {p : Permissions} {r : Nat → Word} {f : Flags} {fs : Word} {post : State → Prop}
    (ex : UserSpan p.executable base code.size)
    (ok : b.checkedPre (some p) post ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩) :
    Returns p ⟨base + BitVec.ofNat 64 off, r, f, m, fs⟩ post := by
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
        rw [Block.checkedPre] at ok
        obtain ⟨t, effect, pc, done⟩ := unpack ok.2
        exact ⟨_, t, .refl, fetch_of_decodeAt mapped h,
          checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect (pc _ rfl), done⟩
      · split at decoded
        · cases Option.some.inj decoded
          rw [Block.checkedPre] at ok
          obtain ⟨t, effect, done⟩ := unpack ok.2
          change Returns p t post at done
          have first := checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect done.pc
          exact Returns.prepend (.single first) done
        · obtain ⟨tail, rest, eq⟩ := Option.map_eq_some_iff.mp decoded
          subst b
          rw [Block.checkedPre] at ok
          obtain ⟨⟨pc, regs, flags, mem, fs'⟩, effect, hp, hm, remaining⟩ := unpack ok.2
          change pc = base + BitVec.ofNat 64 off + BitVec.ofNat 64 n at hp
          change mem = m at hm
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hp
          subst pc mem
          have done := ih _ _ rest remaining
          have first := checked_of_decodeAt mapped ex h (ok.1 _ rfl) effect done.pc
          exact Returns.prepend (.single first) done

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
  | none => exact finishes_block mapped joins off fuel b decoded (plain ok)
  | some p => exact checked mapped joins off fuel b decoded (ex p rfl) ok

end BtcLean.Impl.ISA.X86
