import BtcLean.Impl.ISA.X86.ExecuteContinue

/-!
  # A repeated x86-64 Step reaches Next

  The loop and the next prologue reuse the same frame. The opcode
  index update precedes the second call and the tokenizer cursor
  still points at the suffix of the current script.

  Checked claims:
  * The checked path from the depth check's successor reaches the
    next tokenizer call through the linked RET and both CALLs.
  * The saved callers, engine fields apart from the opcode index,
    and bytes outside the stack and engine remain available.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Execute (ScriptIndex scriptCount scriptCount_first)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {sp fs vm : Word} {f : Flags}
  {i n : Nat} {ordinal index bp ra : Word}

/-- The index store and the next call write the engine's ordinal
and the return link in the original slot. -/
def repeatCall (m : Memory) (sp vm ordinal : Word) : Memory :=
  storeLE 8 (storeLE 8 m (vm + 160) (ordinal + 1)) (sp + 376) (btcdAMD64ExecuteLoopBase + 31)

/-- The repeated call and prologue only update the shared stack
after the engine's index advances. -/
theorem repeatFrame (m : Memory) (sp vm ordinal : Word) :
    Framed (storeLE 8 m (vm + 160) (ordinal + 1))
      (stepStores (repeatCall m sp vm ordinal) sp vm) sp 440 := by
  intro a k gap
  exact (stepStores_framed _ _ _ _ _ gap).trans
    ((gap.storeField 376 8 (by decide)).read_store _ _)

/-- With a nonempty suffix, Step increments the opcode index, returns
false and nil, and the execution loop calls Step on the same engine.
The next prologue calls Next on the embedded tokenizer. -/
theorem repeatNext
    (mapped : Mapped btcdAMD64EngineStepBase btcdAMD64EngineStep m)
    (ex : UserSpan p.executable btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (safe : DisjointRead vm 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (text : DisjointRead sp 440 btcdAMD64EngineStepBase btcdAMD64EngineStep.size)
    (loop : Mapped btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop m)
    (exec : UserSpan p.executable btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (code : DisjointRead vm 440 btcdAMD64ExecuteLoopBase btcdAMD64ExecuteLoop.size)
    (read : UserSpan p.readable vm 440) (write : UserSpan p.writable vm 440)
    (frame : UserSpan p.readable sp 440) (stack : UserSpan p.writable sp 440)
    (apart : DisjointRead sp 440 vm 440) (saved : SavedCalls m sp vm bp ra)
    (top : r 4 = sp + 128) (ptr : r 0 = vm) (lo : r 46 = 0) (hi : r 47 = 0)
    (idx : readLE m (vm + 160) 8 = ordinal) (nil : readLE m (vm + 248) 8 = 0)
    (cursor : signed32 (readLE m (vm + 204) 4) = i)
    (size : readLE m (vm + 184) 8 = BitVec.ofNat 64 n)
    (more : i < n) (limit : n ≤ 10000)
    (script : readLE m (vm + 152) 8 = index) (count : readLE m (vm + 136) 8 = scriptCount index)
    (valid : ScriptIndex index)
    (guard : UserSpan p.readable (r 14 + 16) 8)
    (out : DisjointRead sp 440 (r 14 + 16) 8)
    (clear : DisjointRead vm 440 (r 14 + 16) 8)
    (room : (readLE m (r 14 + 16) 8).toNat < (sp + 256).toNat) :
    CheckedArrives p ⟨btcdAMD64EngineStepBase + 376, r, f, m, fs⟩
      (ToNext (repeatCall m sp vm ordinal) sp fs vm (r 14)) := by
  obtain ⟨_, _, _, _, receiver, link, base, _⟩ := saved
  obtain ⟨_, ⟨pc, rs, flags, heap, tls⟩, path, _, last, dest, rsp, rbp, thread, seg, low, high,
      memory, cont, err, _⟩ :=
    returnMore (f := f) (fs := fs) mapped ex safe read write frame apart top base link ptr idx
      nil cursor size more limit
  dsimp only at dest rsp rbp thread seg low high memory cont err
  subst pc heap tls
  have reload := (apart.flip.storeField 160 8 (by decide)).field 416 8 (by decide)
  obtain ⟨_, ⟨pc, next, fl, heap, tls⟩, run, addr, rsp', rbp', thread', seg', low', high',
      engine, memory⟩ :=
    again (f := flags) (fs := fs) (loop.afterStore 8 (ordinal + 1) (code.storeField 160 8
      (by decide))) exec frame stack rsp ((reload.read_store _ _).trans receiver) cont err
  dsimp only at addr rsp' rbp' thread' seg' low' high' engine memory
  subst pc heap tls
  have current := (mapped.afterStore 8 (ordinal + 1) (safe.storeField 160 8 (by decide))).afterStore
    8 (btcdAMD64ExecuteLoopBase + 31) (text.storeField 376 8 (by decide))
  have changed := apart.storeField 376 8 (by decide)
  have position : readLE (repeatCall m sp vm ordinal) (vm + 152) 8 = index := by
    erw [repeatCall, (changed.field 152 8 (by decide)).read_store]
    simp (disch := decide) only [DisjointRead.read_field]
    exact script
  have total : readLE (repeatCall m sp vm ordinal) (vm + 136) 8 = scriptCount index := by
    erw [repeatCall, (changed.field 136 8 (by decide)).read_store]
    simp (disch := decide) only [DisjointRead.read_field]
    exact count
  obtain ⟨initial, u, tail, result⟩ :=
    callNext (f := fl) (fs := fs) current ex text stack read apart position total valid
      rsp' (rbp'.trans rbp) engine (low'.trans (low.trans lo)) (high'.trans (high.trans hi))
      (by rw [thread', thread]; exact guard)
      (by rw [thread', thread, (out.storeField 376 8 (by decide)).read_store,
            (clear.storeField 160 8 (by decide)).read_store]; exact room)
  rw [thread', thread] at result
  exact ⟨by dsimp only; decide, u, ((path.tail last).trans run).trans tail, result⟩

/-- A read outside the stack and engine keeps its original value
through the repeated Step prologue and call to Next. -/
theorem repeatRead {a : Word} {k : Nat} (stack : DisjointRead sp 440 a k)
    (engine : DisjointRead vm 440 a k) (m : Memory) (ordinal : Word) :
    readLE (stepStores (repeatCall m sp vm ordinal) sp vm) a k = readLE m a k :=
  (repeatFrame m sp vm ordinal _ _ stack).trans
    ((engine.storeField 160 8 (by decide)).read_store _ _)

/-- Engine fields disjoint from the updated index retain their values. -/
theorem repeatField {off : Word} {k : Nat} (apart : DisjointRead sp 440 vm 440)
    (fits : off.toNat + k ≤ 440)
    (safe : ∀ j : Fin k, 8 ≤ (off + BitVec.ofNat 64 j.val - 160).toNat)
    (m : Memory) (ordinal : Word) :
    readLE (stepStores (repeatCall m sp vm ordinal) sp vm) (vm + off) k = readLE m (vm + off) k :=
  (repeatFrame m sp vm ordinal _ _ (by simpa using apart.field off.toNat k fits)).trans
    ((DisjointRead.atOffsets vm safe).read_store _ _)

/-- At the next call to Next the ordinal has advanced, both outer
receivers and links are intact and the tokenizer pointer and link
are in the slots used by Step. -/
theorem repeatSlots (apart : DisjointRead sp 440 vm 440)
    (saved : SavedCalls m sp vm bp ra) (ordinal : Word) :
    let out := stepStores (repeatCall m sp vm ordinal) sp vm
    readLE out (vm + 160) 8 = ordinal + 1 ∧ SavedCalls out sp vm bp ra ∧
      readLE out (sp + 360) 8 = vm + 176 ∧
      readLE out (sp + 120) 8 = btcdAMD64EngineStepBase + 165 := by
  have prior : SavedCalls (storeLE 8 m (vm + 160) (ordinal + 1)) sp vm bp ra :=
    saved.engine apart (Framed.write (by decide) (fun _ _ _ => rfl))
  refine ⟨(repeatFrame m sp vm ordinal _ _ (apart.field 160 8 (by decide))).trans
    (Scan.read_eight ..), ?_⟩
  obtain ⟨a, b, c, d, e, _⟩ := prior
  simp (disch := decide) only [SavedCalls, stepStores, repeatCall, DisjointRead.read_field,
    Scan.read_eight, a, b, c, d, e]
  trivial

end BtcLean.Impl.ISA.X86.Execute
