import BtcLean.Impl.ISA.X86.EvalNopRead

/-!
  # Counting the OP_NOP suffix in x86-64 EvalScript

  The linked table dispatches OP_NOP directly to the stack limit
  test. The main stack contains only the empty element from OP_0.

  Checked claims:
  * An active OP_NOP advances the count and cursor together.
  * Starting at the join after OP_0, at most 201 OP_NOPs reach the
    same join at the final cursor with no intervening allocations.
-/

namespace BtcLean.Impl.ISA.X86.Eval.Copy

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)

set_option maxRecDepth 65536

variable {p : Permissions} {r regs : Nat → Word} {f : Flags} {m heap : Memory}
  {base fs sp err ret stack fresh low canary data stop a : Word} {n k : Nat}
  {live : Word → Prop} {s t : State} {out : Memory} {response : State → Option State}
  {bytes : List UInt8}

/-- A following OP_NOP increments the operation count and returns
to the position update with the singleton stack still intact. -/
theorem NopSite.next {tail : List UInt8}
    (site : NopSite p live r m base low sp fs err ret data stop fresh k s)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (alloc : StackMove.Allocation live p fresh) (more : k + 1 < bytes.length)
    (suffix : bytes.drop (k + 1) = 97 :: tail) (bound : k < 201) :
    CheckedArrives p s (NopSite p live r m base low sp fs err ret data stop fresh (k + 1)) := by
  obtain ⟨initial, ⟨pc, rs, fl, out, seg⟩, run, addr, tls, ⟨top, bp, script⟩, ok, frame,
      cursor, opcode, count⟩ := site.readNop prog reserved env inputs alloc more suffix
  dsimp only at addr tls top bp script ok frame cursor opcode count
  subst pc seg
  obtain ⟨_, ⟨pc, regs, flags, heap, seg⟩, path, dest, thread, same, charged, cur, fp, obj⟩ :=
    dispatchNop (f := fl) frame.exit top bp ok frame.version frame.active opcode frame.empty
      count bound (frame.table inputs) inputs.safe.1 inputs.read
  dsimp only at dest thread same charged cur fp obj
  subst pc seg heap
  have now := frame.after reserved env alloc prog.reader.exec path (NopWrites.count sp out)
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped now.exit.image 0 2048
  have ex := region_span now.exit.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have endAlt : readLE (charge out sp) (sp + 328#64) 8 = 0 + BitVec.ofNat 64 (24 * 0) :=
    now.exit.last
  obtain ⟨_, t, test, next, memory, fsEq, keep⟩ :=
    limit (n := 1) (fs := fs) (f := flags) code fp prog.access env.output.2.1 now.stack
      now.header.1 now.header.2.1 now.exit.alt endAlt (by decide) (by decide)
      (now.exit.exec.2 8016 (by decide +kernel)).1 ex
  rw [ite_eq_right (by decide)] at next
  refine ⟨initial, t, run.trans (path.trans test), next, fsEq,
    ⟨(keep 4 (by decide)).trans cur, (keep 5 (by decide)).trans fp,
      (keep 12 (by decide)).trans (obj.trans script)⟩, ?_⟩
  rw [memory]
  refine ⟨now, ?_, charged⟩
  simp (disch := decide) only [charge, DisjointRead.read_field, cursor]

/-- At most 201 OP_NOPs after OP_0 consume the rest of the script
without changing the stack or making any more external calls. -/
theorem NopSite.loop (site : NopSite p live r m base low sp fs err ret data stop fresh 0 s)
    (prog : Program p m base sp fs err canary ret r data stop (0 :: List.replicate n 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : Resources p live m (base + 1094) sp low (r 7) fs canary)
    (inputs : NopInputs p live m r base low sp err data
      (0 :: List.replicate n 97 : List UInt8).length)
    (alloc : StackMove.Allocation live p fresh) (bound : n ≤ 201) :
    ∃ t, CheckedTrace p s t ∧ NopSite p live r m base low sp fs err ret data stop fresh n t := by
  suffices advance : ∀ k, k ≤ n → ∃ t, CheckedTrace p s t ∧
      NopSite p live r m base low sp fs err ret data stop fresh k t from advance n le_rfl
  intro k le
  induction k with
  | zero => exact ⟨s, .refl, site⟩
  | succ k ih =>
    obtain ⟨t, path, cur⟩ := ih (by omega)
    have suffix : (0 :: List.replicate n 97 : List UInt8).drop (k + 1) =
        97 :: List.replicate (n - (k + 1)) 97 := by
      rw [List.drop_succ_cons, List.drop_replicate,
        show n - k = (n - (k + 1)) + 1 by omega, List.replicate_succ]
    obtain ⟨_, u, step, next⟩ :=
      cur.next prog reserved env inputs alloc (by simp; omega) suffix (by omega)
    exact ⟨u, path.trans step, next⟩

end BtcLean.Impl.ISA.X86.Eval.Copy
