import BtcLean.Impl.ISA.X86.EvalNopRead

/-!
  # Counting the OP_NOP suffix in x86-64 EvalScript

  The linked table dispatches OP_NOP directly to the stack limit
  test. The main stack retains its single initial item.

  Checked claims:
  * An active OP_NOP advances the count and cursor together.
  * After the initial push, at most 201 OP_NOPs reach the same join
    at the final cursor with no intervening allocations.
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

variable {holds : Memory → Prop}

private theorem countItem {regs : Nat → Word} {fl : Flags}
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (bound : k < 201)
    (top : regs 4 = sp) (bp : regs 5 = sp + 1840) (script : regs 12 = r 6)
    (ok : regs 0 = 1)
    (frame : ItemFrame holds p live r m base low sp fs err ret stop fresh out)
    (cursor : readLE out (sp + 184#64) 8 = data + Tokenizer.word (k + 2))
    (opcode : readLE out (sp + 180#64) 4 = 97)
    (count : (readLE out (sp + 100#64) 4).truncate 32 = BitVec.ofNat 32 k) :
    CheckedArrives p ⟨base + 533, regs, fl, out, fs⟩
      (ItemSite holds p live r m base low sp fs err ret data stop fresh (k + 1)) := by
  obtain ⟨initial, ⟨pc, regs, flags, heap, seg⟩, path, dest, thread, same, charged, cur, fp, obj⟩ :=
    dispatchNop (f := fl) frame.exit top bp ok frame.version frame.active opcode frame.empty
      count bound (frame.table inputs) inputs.safe.1 inputs.read
  dsimp only at dest thread same charged cur fp obj
  subst pc seg heap
  have now := frame.after reserved env prog.reader.exec path (NopWrites.count sp out)
  have fits : 0 + 2048 ≤ coreAMD64EvalScript.size := by decide +kernel
  have code := region_mapped now.exit.image 0 2048
  have ex := region_span now.exit.exec fits
  rw [BitVec.add_zero, ← body_eq] at code ex
  have endAlt : readLE (charge out sp) (sp + 328#64) 8 = 0 + BitVec.ofNat 64 (24 * 0) :=
    now.exit.last
  obtain ⟨_, t, test, next, memory, fsEq, keep⟩ :=
    limit (n := 1) (fs := fs) (f := flags) code fp prog.access env.read now.stack
      now.header.1 now.header.2.1 now.exit.alt endAlt (by decide) (by decide)
      (now.exit.exec.2 8016 (by decide +kernel)).1 ex
  rw [ite_eq_right (by decide)] at next
  refine ⟨initial, t, path.trans test, next, fsEq,
    ⟨(keep 4 (by decide)).trans cur, (keep 5 (by decide)).trans fp,
      (keep 12 (by decide)).trans (obj.trans script)⟩, ?_⟩
  rw [memory]
  refine ⟨now, ?_, charged⟩
  simp (disch := decide) only [charge, DisjointRead.read_field, cursor]

/-- A following OP_NOP increments the operation count and returns
to the position update with the singleton stack still intact. -/
theorem ItemSite.next {tail : List UInt8}
    (site : ItemSite holds p live r m base low sp fs err ret data stop fresh k s)
    (prog : Program p m base sp fs err canary ret r data stop bytes)
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data bytes.length)
    (more : k + 1 < bytes.length)
    (suffix : bytes.drop (k + 1) = 97 :: tail) (bound : k < 201) :
    CheckedArrives p s
      (ItemSite holds p live r m base low sp fs err ret data stop fresh (k + 1)) := by
  obtain ⟨initial, ⟨pc, rs, fl, out, seg⟩, run, addr, tls, ⟨top, bp, script⟩, ok, frame,
      cursor, opcode, count⟩ := site.readNop prog reserved env inputs more suffix
  dsimp only at addr tls top bp script ok frame cursor opcode count
  subst pc seg
  obtain ⟨_, t, path, done⟩ :=
    countItem (fl := fl) prog reserved env inputs bound top bp script ok frame cursor opcode count
  exact ⟨initial, t, run.trans path, done⟩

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
  obtain ⟨_, t, path, dest, thread, regs, now, pos, cnt⟩ :=
    countItem (fl := fl) prog reserved (env.loopAccess reserved alloc) inputs bound top bp script
      ok frame.toItem cursor opcode count
  exact ⟨initial, t, run.trans path, dest, thread, regs, NopFrame.ofItem now, pos, cnt⟩

private theorem runSuffix (op : UInt8) (ready : Nat → State → Prop)
    (site : ready 0 s) (bound : n ≤ 201)
    (next : ∀ k t, ready k t → k + 1 < (op :: List.replicate n 97).length →
      (op :: List.replicate n 97).drop (k + 1) = 97 :: List.replicate (n - (k + 1)) 97 →
      k < 201 → CheckedArrives p t (ready (k + 1))) :
    ∃ t, CheckedTrace p s t ∧ ready n t := by
  suffices advance : ∀ k, k ≤ n → ∃ t, CheckedTrace p s t ∧ ready k t from advance n le_rfl
  intro k le
  induction k with
  | zero => exact ⟨s, .refl, site⟩
  | succ k ih =>
    obtain ⟨t, path, cur⟩ := ih (by omega)
    have suffix : (op :: List.replicate n 97 : List UInt8).drop (k + 1) =
        97 :: List.replicate (n - (k + 1)) 97 := by
      rw [List.drop_succ_cons, List.drop_replicate,
        show n - k = (n - (k + 1)) + 1 by omega, List.replicate_succ]
    obtain ⟨_, u, step, next⟩ :=
      next k t cur (by simp; omega) suffix (by omega)
    exact ⟨u, path.trans step, next⟩

/-- At most 201 OP_NOPs after a leading constant consume the rest of the script
without changing the stack or making any more external calls. -/
theorem ItemSite.loop {op : UInt8}
    (site : ItemSite holds p live r m base low sp fs err ret data stop fresh 0 s)
    (prog : Program p m base sp fs err canary ret r data stop (op :: List.replicate n 97))
    (reserved : Numeric.LiveExit live base sp (r 7) err)
    (env : LoopAccess p holds low sp (r 7) fs)
    (inputs : NopInputs p live m r base low sp err data
      (op :: List.replicate n 97 : List UInt8).length)
    (bound : n ≤ 201) :
    ∃ t, CheckedTrace p s t ∧
      ItemSite holds p live r m base low sp fs err ret data stop fresh n t := by
  apply runSuffix op (ItemSite holds p live r m base low sp fs err ret data stop fresh) site bound
  exact fun _ _ cur more suffix budget => cur.next prog reserved env inputs more suffix budget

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
  apply runSuffix 0 (NopSite p live r m base low sp fs err ret data stop fresh) site bound
  exact fun _ _ cur more suffix budget => cur.next prog reserved env inputs alloc more suffix budget

end BtcLean.Impl.ISA.X86.Eval.Copy
