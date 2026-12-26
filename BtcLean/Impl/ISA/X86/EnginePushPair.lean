import BtcLean.Impl.ISA.X86.EnginePushMark

/-!
  # The x86-64 script-pair request after a P2SH match

  A matching locking script causes NewEngine to scan the unlocking
  script before requesting storage for the two Go slice headers.
  This call reuses the later parser's stack. Its separation from
  the first allocation is needed before the second request.

  Checked claims:
  * With P2SH active and a bounded push-only unlocking script,
    the checked constructor reaches its second typed allocation.
  * The P2SH marker is set, all other initialized bytes remain
    intact and the script spills and live reads survive.
  * The only external transition so far is the first allocation.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {live : Word → Prop}
  {sp vm fs script len cap : Word} {sig pk : List UInt8} {s : State}
  {respond : State → Option State}

/-- The script-pair allocation sees the initialized, P2SH-marked
engine, the original arguments and the linked 48-byte type. -/
def AtMarkedPair (p : Permissions) (live : Word → Prop) (sp fs vm : Word)
    (m : Memory) (r : Nat → Word) (script len cap : Word) (t : State) : Prop :=
  ObjectCall p sp (r 14) fs (btcdAMD64NewEngineBase + 824) btcdAMD64ScriptPairTypeBase
    btcdAMD64ScriptPairType 48 t ∧ Allocated p live sp vm 440 ∧ Marked t.mem vm r ∧
  readLE t.mem (sp + 184) 8 = vm ∧ Spills m t.mem sp r script len cap ∧
  Preserved live sp 296 m t.mem

/-- The marker store and pushed link preserve the engine pointer,
live memory and original arguments for the script-pair allocation. -/
theorem AfterPush.requestPair (env : Setup p live sp m)
    (done : AfterPush p live sp fs vm m r script len cap s) :
    CheckedArrives p s (AtMarkedPair p live sp fs vm m r script len cap) := by
  obtain ⟨pc, rs, flags, heap, tls⟩ := s
  obtain ⟨addr, stack, bp, tg, segment, low, high, yes, fresh, init, slot, args, kept⟩ := done
  dsimp only at addr stack bp tg segment low high yes init slot args kept
  subst pc tls
  have setup := env.after kept
  obtain ⟨user, ⟨pc, cur, cc, out, tls⟩, path, dest, top, base, thread, seg, lo, hi, ty, mem⟩ :=
    markHash (f := flags) (fs := fs) setup.engine.1 setup.engine.2.1
      (fresh.apart setup.engine.2.2.1) env.read env.write fresh.2.1 slot stack yes
  dsimp only at dest top base thread seg lo hi ty mem
  subst pc tls out
  have marked : Framed heap (mark heap vm) vm 440 :=
    Framed.write (by decide) (fun _ _ _ => rfl)
  have link : Framed (mark heap vm)
      (storeLE 8 (mark heap vm) sp (btcdAMD64NewEngineBase + 824)) sp 296 := by
    simpa using Framed.write (m := mark heap vm) (heap := mark heap vm) (off := 0)
      (width := 8) (size := 296) (sp := sp) (v := btcdAMD64NewEngineBase + 824)
      (by decide) (fun _ _ _ => rfl)
  have current := (fresh.preserved kept marked).trans (Core.Heap.of_framed link)
  have ready := env.after current
  have read : UserSpan p.readable sp 8 := by simpa using env.read.field 0 8 (by decide)
  refine ⟨user, _, path, ⟨rfl, top, base.trans bp, thread.trans tg, rfl, lo.trans low,
    hi.trans high, read, Scan.read_eight .., ty, ready.allocator.1, ready.allocator.2.1,
    ready.pairType.1, ready.pairType.2.1, ?_⟩, fresh, ⟨heap, init, ?_⟩, ?_,
    (args.afterEngine fresh.2.2.2 marked).afterLink _, current⟩
  · have obs := BtcLean.Impl.Btcd.RiscV.Text.readText (by decide +kernel) ready.pairType.1
      0 8 (by decide +kernel)
    rw [BitVec.add_zero] at obs
    dsimp only
    rw [ty, obs]
    decide +kernel
  · intro off n fits
    exact link _ _ (by simpa using fresh.2.2.2.flip.field off.toNat n fits)
  · have away : DisjointRead sp 8 (sp + 184) 8 := by
      simpa using (show DisjointRead (sp + 0#64) 8 (sp + 184) 8 from
        DisjointRead.atOffsets _ (by decide))
    dsimp only
    rw [away.read_store]
    exact (marked _ _ (fresh.2.2.2.field 184 8 (by decide))).trans slot

/-- With P2SH active, a matching locking script and a bounded
push-only unlocking script, the constructor reaches the second
allocation with the engine marked for P2SH. CLEANSTACK, SIGPUSHONLY
and the write barrier are off. The scanner frame misses the first
allocation, and the ordinary parser inputs and scanner image are live. -/
theorem requestScriptsHash {i count : Nat} (env : Setup p live sp m)
    (e : Spend.Entry (UserSpan p.readable) m sp (r 7) (r 6) i count sig.length)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (push : (((r 8).truncate 32).zeroExtend 64).getLsbD 10 = false)
    (active : (((r 8).truncate 32).zeroExtend 64).getLsbD 0 = true)
    (stack : r 4 = sp + 200) (lo : r 46 = 0) (hi : r 47 = 0)
    (runtime : ObjectRuntime p live respond ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ sp (r 14) fs
      (btcdAMD64NewEngineBase + 261) btcdAMD64EngineTypeBase btcdAMD64EngineType 440)
    (apart : ∀ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t →
      DisjointRead (child sp) 248 vm 440)
    (free : StackClearAt true live sp)
    (image : ParserImage p live m sp (r 14)) (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 14) e.script e.cap sig)
    (second : ParseInput p live m sp (r 14) (r 0) (r 1) pk)
    (size : r 3 = word pk.length) (hash : Script.isPayToScriptHash pk = true)
    (bound : sig.length < 2 ^ 31) (valid : Script.isPushOnly sig = true) :
    ∃ vm t, ViaObject p live respond sp (r 14) fs (btcdAMD64NewEngineBase + 261)
      btcdAMD64EngineTypeBase btcdAMD64EngineType 440 vm ⟨btcdAMD64NewEngineBase, r, f, m, fs⟩ t ∧
      AtMarkedPair p live sp fs vm m r e.script (word sig.length) e.cap t := by
  have nonempty : r 3 ≠ 0 := by
    simp only [Script.isPayToScriptHash, Bool.and_eq_true, beq_iff_eq] at hash
    rw [size, hash.1.1.1]
    decide
  have room : (readLE m (r 14 + 16) 8).toNat < (sp + 136).toNat := by
    have low := first.access.layout.read.1
    have high := env.read.1
    have guard := image.room
    have eq := congrArg BitVec.toNat (child_top sp)
    rw [BitVec.toNat_add] at eq ⊢
    change ((child sp).toNat + 232) % 2 ^ 64 = sp.toNat at eq
    change _ < (sp.toNat + 136) % 2 ^ 64
    omega
  obtain ⟨vm, t, path, ready⟩ :=
    prepareChecks env e (.inr nonempty) stack lo hi first.access.guard room runtime
  obtain ⟨_, u, select, call⟩ := ready.toPush env clean push active second size hash
  obtain ⟨_, v, run, _, ret, done⟩ :=
    call.run env image scanner free (apart vm t path) first bound valid
  obtain ⟨_, w, tail, marked⟩ := done.requestPair env
  exact ⟨vm, w, path.append (select.trans ((run.tail ret).trans tail)), marked⟩

end BtcLean.Impl.ISA.X86.NewEngine
