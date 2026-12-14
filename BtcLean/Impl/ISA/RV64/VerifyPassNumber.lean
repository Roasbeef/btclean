import BtcLean.Impl.ISA.RV64.VerifyPassStack
import BtcLean.Impl.ISA.RV64.VerifyNumericUnlock

/-!
  # The RV64 locking script receives the number produced by scriptSig

  Each allocation preserves only the regions that were kept live.
  We recover the loaded verifier and the import slot from those
  regions before invoking the second pair of fills.

  Checked claims:
  * The verifier can call the binding stub after both allocations.
  * With P2SH off the second interpreter receives the actual vector
    and the encoded number chosen in the unlocking script.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Numeric (Success Both)

set_option maxRecDepth 65536

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {bias sp low guard fn canary data stop buf fresh err a : Word} {count n : Nat} {op : UInt8}
  {live : Word → Prop} {response : State → Option State} {s t : State}

/-- Every protected instruction byte still has its linked value
after the interpreter and allocator return. -/
theorem Protected.mapped {image : Array (BitVec 8)}
    (range : Protected live sp low err a image.size)
    (keep : ∀ x k, Protected live sp low err x k → readLE heap x k = readLE m x k)
    (text : Text.Mapped a image m) : Text.Mapped a image heap := by
  intro i hi
  have eq := keep _ _ (range.field i 1 (by omega))
  rw [readByte, readByte] at eq
  apply Eq.trans _ (text i hi)
  simpa [word, BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq

/-- The verifier and its import stub remain available after
allocation if their images and binding slot were protected. -/
theorem Context.protectedReads (ctx : Context p m bias sp err fn)
    (body : Protected live sp low err (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low err (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low err (bias + coreRV64MemsetSlot) 8)
    (keep : ∀ x k, Protected live sp low err x k → readLE heap x k = readLE m x k) :
    Context p heap bias sp err fn :=
  { ctx with text := body.mapped keep ctx.text
             library := { ctx.library with
               text := stub.mapped keep ctx.library.text
               resolved := (keep _ _ slot).trans ctx.library.resolved } }

private theorem allocOutside {ptr : Word} {size : Nat}
    (alloc : Heap.Fresh live p.readable p.writable 0 0 ptr size)
    (frame : Span live sp 720) (childFrame : Span live (child sp) 1744)
    (status : err ≠ 0 → Span live err 4) : Outside sp err ptr size :=
  ⟨(alloc.apart frame).flip, (alloc.apart childFrame).flip,
    fun h => (alloc.apart (status h)).flip⟩

/-- The encoded number and the pointers in its stack element
survive every verifier write outside their allocations. -/
theorem Preserved.number (keep : Preserved sp err m heap)
    (slot : Outside sp err fresh 24) (byte : Outside sp err buf 1)
    (pos : 0 < n) (bound : n ≤ 16)
    (h : Output.Holds m fresh buf (buf + 1) (Script.ScriptNum.encode n)) :
    Output.Holds heap fresh buf (buf + 1) (Script.ScriptNum.encode n) := by
  have len : (Script.ScriptNum.encode n).length = 1 := by interval_cases n <;> decide +kernel
  exact ⟨h.1.after fun i hi => keep _ _ (slot.field i 8 hi),
    fun i hi => (keep.byte byte (len ▸ hi)).trans (h.2 i hi)⟩

/-- A successful numeric unlocking script with P2SH disabled
delivers its encoded byte to the linked locking-script entry. -/
theorem passNumber {bytes : List UInt8}
    (env : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (frame : Span live sp 720) (pos : 0 < n) (bound : n ≤ 16)
    (ctx : Context p m bias sp (r 15) fn)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (runtime : Memset.Runtime p fn response) (off : r 13 &&& 1 = 0)
    (done : Success p live s.regs s.mem low (child sp) n buf fresh t)
    (start : Unlocked live bias sp low guard canary r m bytes buf fresh t) :
    ∃ u, Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
      Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  obtain ⟨pc, yes, ptr, chosen, args, empty, saved, header, _, keep⟩ := start
  obtain ⟨_, _, _, byte, item, _, holds, _⟩ := done
  obtain ⟨u, path, next, witness, bit, effect, words, saves⟩ :=
    passStack (ctx.protectedReads body stub slot keep) runtime pc yes ptr args saved off
  have status := fun nz => (env.reserved.status nz).1
  have bufSafe := allocOutside byte frame env.reserved.frame status
  have vecSafe := allocOutside item (frame.mono (fun _ h => Or.inl h))
    (env.reserved.frame.mono (fun _ h => Or.inl h))
    (fun nz => (status nz).mono (fun _ h => Or.inl h))
  refine ⟨u, path, next, witness.trans chosen, bit.trans off, ?_, saves, ?_,
    effect.number vecSafe bufSafe pos bound holds,
    fun x k safe => (effect x k safe.2.2).trans (keep x k safe)⟩
  · unfold Keeps at words
    simpa (disch := decide) only [EmptyCopy, words] using empty
  · simp only [Output.Header, BitVec.add_assoc] at header ⊢
    unfold Keeps at words
    simpa (disch := decide) only [words] using header

/-- With P2SH and SIGPUSHONLY off, the linked verifier reaches the
second interpreter with the same item the independent evaluator
produces from the input script. The only external calls are four
fills and two allocations. -/
theorem reachPkNumeric {input : TxIn}
    (sig : input.scriptSig.code.val = List.replicate count 97 ++ [op])
    (limit : count ≤ 201) (pos : 0 < n) (bound : n ≤ 16) (opcode : op.toNat = 80 + n)
    (loaded : Loaded p m bias sp (r 15) fn) (frames : Frames p sp)
    (env : Environment p m (bias + coreRV64EvalScriptBase) sp (r 15) guard canary)
    (runtime : Memset.Runtime p fn response) (ready : WitnessReady p m bias sp)
    (stack : r 2 = sp + 720) (off : r 13 &&& 32 = 0)
    (unlock : Locking p m (bias + coreRV64EvalScriptBase) sp (r 15) guard (r 10)
      data stop input.scriptSig.code.val)
    (apart : DisjointRead (child sp + -112) 112 (r 10) 32)
    (readable : Span p.readable data (count + 1))
    (read : DataAccess p.readable
      (bias + coreRV64EvalScriptBase + 1318 + 0x365c6e#64 + BitVec.ofNat 64 (4 * 18)) 4)
    (frame : Span live sp 720)
    (num : Numeric p live m (bias + coreRV64EvalScriptBase) sp low guard canary r n)
    (body : Protected live sp low (r 15) (bias + coreRV64VerifyScriptBase) part.size)
    (stub : Protected live sp low (r 15) (bias + coreRV64MemsetPLTBase) coreRV64MemsetPLT.size)
    (slot : Protected live sp low (r 15) (bias + coreRV64MemsetSlot) 8)
    (noCopy : r 13 &&& 1 = 0)
    (heap : UnlockHeap p live fn response bias sp low guard r m) :
    ∃ s t u buf fresh,
      Memset.Via p fn response [sp + 217, sp + 258]
        ⟨bias + coreRV64VerifyScriptBase, r, m⟩ s ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 224 (r 10) 216 s ∧
      Both p live response (bias + coreRV64EvalScriptBase + 1318) low buf fresh s t ∧
      Success p live s.regs s.mem low (child sp) n buf fresh t ∧
      (∀ flags checker, Script.eval flags .base checker 0 input.scriptSig.code.val [] =
        .ok [Script.ScriptNum.encode n]) ∧
      Memset.Via p fn response [sp + 345, sp + 386] t u ∧
      EvalCall (bias + coreRV64VerifyScriptBase) sp guard r 328 (r 11) 344 u ∧
      u.regs 18 = selectedWitness (bias + coreRV64VerifyScriptBase) (r 12) ∧
      readLE u.mem (sp + 8) 8 = 0 ∧
      EmptyCopy u.mem sp ∧ Saved u.mem sp canary r ∧
      Output.Header u.mem (sp + 56) fresh (fresh + 24) (fresh + 24) ∧
      Output.Holds u.mem fresh buf (buf + 1) (Script.ScriptNum.encode n) ∧
      ∀ a k, Protected live sp low (r 15) a k → readLE u.mem a k = readLE m a k := by
  obtain ⟨s, t, buf, fresh, path, call, run, done, start⟩ :=
    unlock_numeric sig limit pos bound opcode loaded frames env runtime ready stack off
      unlock apart readable read frame num heap
  obtain ⟨u, passed⟩ :=
    passNumber num frame pos bound (loaded.context frames) body stub slot runtime noCopy done start
  refine ⟨s, t, u, buf, fresh, path, call, run, done, ?_, passed⟩
  intro flags checker
  rw [sig]
  exact Spend.eval_positiveNops flags checker limit pos bound opcode

end BtcLean.Impl.ISA.RV64.Verify
