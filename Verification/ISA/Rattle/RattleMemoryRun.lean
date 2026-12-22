import RattleMemoryRAM
import RattleResolves

/-!
  # Answers from a physical byte array

  This finite relation follows actual request continuations. Every
  numeric answer in range and either Boolean answer must work. The
  memory side uses one contiguous translation, stable instruction
  bytes and immediate physical writes. This describes a responder
  for Rattle's program tree, without claiming an MMU or scheduler run.

  Checked claims:
  * A successful program returns a result meeting its postcondition.
  * A second program can follow each result while keeping physical memory.
  * Every dispatch with checked effects can run against the byte array.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A finite execution against a contiguous physical mapping, quantifying
over all local choices. Any exit or unsupported request fails this relation. -/
inductive RamRun {α : Type} (bias : Nat) (post : Contents → α → Prop) :
    Contents → Prog α → Prop where
  /-- A final value and physical memory satisfy the postcondition. -/
  | ret {ram : Contents} {x : α} (done : post ram x) : RamRun bias post ram (.ret x)
  /-- Both answers to an implementation choice lead to completion. -/
  | choice {ram : Contents} {d : Choice} {k : Bool → Prog α}
      (tail : ∀ b, RamRun bias post ram (k b)) : RamRun bias post ram (.ask (.choice d) k)
  /-- Every numeric response up to the requested bound leads to completion. -/
  | any {ram : Contents} {n : Nat} {k : Nat → Prog α}
      (tail : ∀ x, x ≤ n → RamRun bias post ram (k x)) :
      RamRun bias post ram (.ask (.any n) k)
  /-- Translation adds the chosen offset to a low user address. -/
  | translate {ram : Contents} {a : Word} {kind : AccessKind} {k : Translation → Prog α}
      (user : a.toNat < 2 ^ 47) (tail : RamRun bias post ram (k (.ok (bias + a.toNat)))) :
      RamRun bias post ram (.ask (.translate a ⟨kind, .user, .b64⟩) k)
  /-- Fetches include the retained instruction bytes. -/
  | fetch {ram : Contents} {loc : Loc} {k : Option (List Byte) → Prog α}
      (tail : RamRun bias post ram (k (some (loc.map ram.get)))) :
      RamRun bias post ram (.ask (.fetch loc) k)
  /-- The physical bytes determine the full load reply. -/
  | load {ram : Contents} {loc : Loc} {k : loc.Value → Prog α}
      (tail : RamRun bias post ram (k (ram.read (8 * loc.length) loc))) :
      RamRun bias post ram (.ask (.load loc) k)
  /-- An ordinary store changes the physical bytes before acknowledgment. -/
  | store {ram : Contents} {bs : Bytes} {k : Unit → Prog α}
      (tail : RamRun bias post (ram.write bs) (k ())) :
      RamRun bias post ram (.ask (.store .plain bs) k)
  /-- A fence discards stale instruction bytes without modifying physical memory. -/
  | fence {ram : Contents} {k : Unit → Prog α}
      (tail : RamRun bias post ram (k ())) :
      RamRun bias post ram (.ask (.fence .discardRewritten) k)

variable {α β : Type} {bias : Nat} {ram : Contents} {post : Contents → α → Prop}
  {tree : Prog α}

/-- The relation has an actual result even at a zero bound on a numeric choice. -/
theorem RamRun.result (h : RamRun bias post ram tree) : ∃ out x, post out x := by
  induction h with
  | ret done => exact ⟨_, _, done⟩
  | choice _ ih => exact ih false
  | any _ ih => exact ih 0 (Nat.zero_le _)
  | translate _ _ ih | fetch _ ih | load _ ih | store _ ih | fence _ ih => exact ih

/-- Binding a continuation preserves the physical memory produced by the
first computation at each possible result. -/
theorem RamRun.bind (h : RamRun bias post ram tree) (f : α → Prog β)
    {final : Contents → β → Prop}
    (next : ∀ out x, post out x → RamRun bias final out (f x)) :
    RamRun bias final ram (tree.bind f) := by
  induction h with
  | ret done => exact next _ _ done
  | choice _ ih => exact .choice ih
  | any _ ih => exact .any ih
  | translate user _ ih => exact .translate user ih
  | fetch _ ih => exact .fetch ih
  | load _ ih => exact .load ih
  | store _ ih => exact .store ih
  | fence _ ih => exact .fence ih

/-- If the responder satisfies every leaf property, the tree satisfies
it for every local choice, including every numeric answer in range. -/
theorem Resolves.realize {P : Prog α → Prop} (h : Resolves P tree)
    (leaf : ∀ t, P t → RamRun bias post ram t) : RamRun bias post ram tree := by
  induction h with
  | done done => exact leaf _ done
  | choice _ ih => exact .choice ih
  | any _ ih => exact .any ih

private theorem page_aligned {a : Word} {n : Nat} (page : bias % pageBytes = 0)
    (width : n = 4 ∨ n = 8) (aligned : a.toNat % n = 0) : (bias + a.toNat) % n = 0 := by
  change bias % 4096 = 0 at page
  rcases width with rfl | rfl <;> omega

private theorem user_start {a : Word} {n : Nat} {permit : Word → Prop}
    (span : UserSpan permit a n) (width : n = 4 ∨ n = 8) : a.toNat < 2 ^ 47 := by
  have h := (span.2 0 (by omega)).1
  simpa using h

/-- A page-aligned bias yields all of the physical replies required
by a completed dispatch, preserving agreement at every user byte. -/
theorem Effects.realize {p : RV64.Permissions} {m last : Memory} {q : Regs}
    {body : Prog (Unit × Regs)} {final : Contents → Unit × Regs → Prop}
    (effects : Effects p m body last q) (page : bias % pageBytes = 0)
    (mem : Backs bias ram m) (done : ∀ out, Backs bias out last → final out ((), q)) :
    RamRun bias final ram body := by
  induction effects generalizing ram with
  | ret => exact .ret (done _ mem)
  | fence _ ih => exact .fence (ih mem done)
  | read span width aligned events _ ih =>
    obtain ⟨k, rfl, hk⟩ := events
    refine .translate (user_start span width) ?_
    obtain ⟨f, load, finish⟩ := hk _ (page_aligned page width aligned)
    rw [load]
    apply RamRun.load
    rw [(mem.bytes span).reply (by omega), finish]
    exact ih mem done
  | write span width aligned events _ ih =>
    obtain ⟨k, rfl, hk⟩ := events
    refine .translate (user_start span width) ?_
    rw [hk _ (page_aligned page width aligned)]
    apply RamRun.store
    exact ih (mem.store _ span (by omega)) done

#assert_axioms RamRun.result
#assert_axioms RamRun.bind
#assert_axioms Resolves.realize
#assert_axioms Effects.realize

end BtcLean.Impl.ISA.X86.Rattle
