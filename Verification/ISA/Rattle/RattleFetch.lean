import RattleDecisions
import RattleMemoryEvents
import X86.Fetch

/-!
  # Instruction fetch from mapped x86 code

  Rattle keeps a copy of bytes fetched in the same aligned eight-byte
  block. The next fetch must return those bytes again unchanged. We
  expose each translation and fetch, including the retained bytes.

  Checked claims:
  * A permitted byte is fetched at the current user instruction pointer.
  * A successful exact decode runs the parser on these memory events.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open _root_.X86.Decode (Dialect Parser)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- The first byte in a new eight-byte block starts an empty history. -/
def retained (pa : PAddr) (held : Bytes) : Bytes :=
  if Physical.aligned pa 8 then [] else held

/-- The program requests each byte in order from the current instruction
pointer. Every successful page placement and stable code response leads
to the next request and ultimately to the given continuation. -/
def Fetches {α : Type} (tree : Prog α) (pc : Word) (held : Bytes)
    (bytes : List Byte) (next : Prog α) : Prop :=
  match bytes with
  | [] => tree = next
  | b :: bs =>
    ∃ k, tree = .ask (.translate pc ⟨.execute, .user, .b64⟩) k ∧
      ∀ pa : PAddr, ∃ f, k (.ok pa) = .ask (.fetch (pa :: (retained pa held).loc)) f ∧
        Fetches (f (some (b :: (retained pa held).map Prod.snd))) (pc + 1)
          ((pa, b) :: retained pa held) bs next

/-- A continuation after the last fetch leaves all byte requests unchanged. -/
theorem Fetches.bind {α β : Type} {tree next : Prog α} {pc : Word}
    {held : Bytes} {bytes : List Byte} (h : Fetches tree pc held bytes next)
    (g : α → Prog β) : Fetches (tree.bind g) pc held bytes (next.bind g) := by
  induction bytes generalizing tree held pc with
  | nil => rw [Fetches] at h ⊢; rw [h]
  | cons b bs ih =>
    rw [Fetches] at h ⊢
    obtain ⟨k, rfl, hk⟩ := h
    refine ⟨fun t => (k t).bind g, rfl, ?_⟩
    intro pa
    obtain ⟨f, fetch, step⟩ := hk pa
    exact ⟨fun z => (f z).bind g, congrArg (fun t => Prog.bind t g) fetch, ih step⟩

private theorem locate_code (e : Sem.Env) (r : Regs) (flat : Flat r)
    (user : r.rip.toNat < 2 ^ 47) :
    Translates (Sem.locateCode r.rip e r) .execute r.rip 1 (fun p => .ret (p, r)) := by
  have long : r.in64BitMode = true := by rw [Regs.in64BitMode, flat.1]; rfl
  have allow : Sem.checkLass .cs r.rip 1 .execute e r = .ret ((), r) := by
    unfold Sem.checkLass
    change Sem.raiseIf (Segmentation.lassViolation r _ r.rip 1) _ e r = _
    rw [Segmentation.lassViolation, flat.2.2.2]
    rfl
  have acc : Sem.programAccess .execute e r = .ret (⟨.execute, .user, .b64⟩, r) := by
    unfold Sem.programAccess
    rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl), flat.2.1, Regs.addressWidth, long]
    rfl
  unfold Sem.locateCode
  rw [bind_ret _ (code_address e r _ flat.1 (canonical_user r _ user)), bind_ret _ allow]
  unfold Sem.translateLinear
  rw [bind_ret _ acc]
  exact ⟨_, rfl, fun _ _ => rfl⟩

private theorem octet (e : Sem.Env) (r : Regs) (flat : Flat r)
    (user : r.rip.toNat < 2 ^ 47) (held : Bytes) (b : Byte) :
    ∃ k, Decode.nextByte held e r =
      .ask (.translate r.rip ⟨.execute, .user, .b64⟩) k ∧
      ∀ pa : PAddr, ∃ f, k (.ok pa) = .ask (.fetch (pa :: (retained pa held).loc)) f ∧
        f (some (b :: (retained pa held).map Prod.snd)) =
          .ret (some (b, (pa, b) :: retained pa held), { r with rip := r.rip + 1 }) := by
  unfold Decode.nextByte
  rw [bind_ret _ (show Sem.regs e r = .ret (r, r) by rfl)]
  obtain ⟨g, tr, ht⟩ := locate_code e r flat user
  change ∃ k, Prog.bind (Sem.locateCode r.rip e r) _ = _ ∧ _
  rw [tr]
  refine ⟨_, rfl, ?_⟩
  intro pa
  dsimp only
  rw [ht pa (Nat.mod_one _)]
  refine ⟨_, rfl, ?_⟩
  change Prog.ret (_, _) = _
  simp [retained]

private theorem parse_exact (e : Sem.Env) (r : Regs) (flat : Flat r)
    {permit : Word → Prop} {bs : List Byte} {op : Instr} {q : Parser Instr}
    (span : UserSpan permit r.rip bs.length) (ok : q.run bs = some op)
    (seen : List Byte) (held : Bytes) :
    Fetches (Decode.fetch (fun _ _ => true) seen held q e r) r.rip held bs
      (.ret (some op, { r with rip := r.rip + BitVec.ofNat 64 bs.length })) := by
  induction bs generalizing r seen held q with
  | nil =>
    cases q <;> simp only [Parser.run, reduceCtorEq, Option.some.injEq] at ok
    subst op
    rw [Fetches, Decode.fetch]
    simp only [List.length_nil, BitVec.add_zero]
    rfl
  | cons b bs ih =>
    cases q <;> simp only [Parser.run, reduceCtorEq] at ok
    rename_i step
    have first := (span.2 0 (by simp)).1
    rw [BitVec.add_zero] at first
    have rest : UserSpan permit (r.rip + 1) bs.length := span.field 1 _ (by simp [Nat.add_comm])
    obtain ⟨k, tr, hk⟩ := octet e r flat first held b
    rw [Fetches, Decode.fetch]
    change ∃ f, Prog.bind (Decode.nextByte held e r) _ = _ ∧ _
    rw [tr]
    refine ⟨_, rfl, ?_⟩
    intro pa
    obtain ⟨f, load, tail⟩ := hk pa
    dsimp only
    rw [load]
    refine ⟨_, rfl, ?_⟩
    rw [tail]
    have cut := ih { r with rip := r.rip + 1 } flat rest ok (seen ++ [b])
      ((pa, b) :: retained pa held)
    change Fetches _ (r.rip + 1) _ _ (.ret (some op,
        { r with rip := r.rip + 1 + BitVec.ofNat 64 bs.length })) at cut
    rw [List.length_cons, Nat.add_comm bs.length, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact cut

/-- Every permitted exact slice is consumed by Rattle's instruction fetch
under all successful translations and stable reads of the mapped code.
The next instruction pointer advances by precisely the slice length. -/
theorem fetch_exact (e : Sem.Env) (r : Regs) (flat : Flat r) (d : Dialect)
    {permit : Word → Prop} {bs : List Byte} {i : Instr}
    (span : UserSpan permit r.rip bs.length) (ok : decodeBytes d bs = some i) :
    Fetches (Decode.fetch (fun _ _ => true) [] [] (_root_.X86.decode d) e r) r.rip [] bs
      (.ret (some i, { r with rip := r.rip + BitVec.ofNat 64 bs.length })) :=
  parse_exact e r flat span ok [] []

#assert_axioms Fetches.bind
#assert_axioms fetch_exact

end BtcLean.Impl.ISA.X86.Rattle
