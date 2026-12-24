import BtcLean.Impl.ISA.RV64.VerifyScriptImage
import BtcLean.Impl.ISA.RV64.VerifyScriptStored

/-!
  # The RV64 Core script-code object for any locking script

  Compose the storage choice, the possible malloc call and the byte
  loop of EvalChecksig. The result names the private CScript and the
  address of its bytes without fixing a script template.

  Checked claims:
  * respondCode extends the common service by one allocation and one release.
  * storeCode reaches the signature-version branch with the whole script stored.
  * The path changes only the lower helper frame and the new allocation.
  * No allocator reply occurs for a script code of at most 28 bytes.
-/

namespace BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.SpendImages
open VerifyWitness (away allocate)
open VerifySequencePool (permissions respond)
open VerifySequenceFixture (readable writable access imageIndex executable)
open Tokenizer (word Keeps)
open Scan (Framed)

set_option maxRecDepth 65536

variable {script : List UInt8} {array bits : Word} {s t u call : State} {m heap : Memory}

/-- The service also answers the allocation and release of a long script
code at the two return links inside EvalChecksig. -/
def respondCode (s : State) : Option State :=
  if s.pc = 0x5500 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 322 ∧
      28 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 10000 then
    some (allocate s codeBuffer)
  else if s.pc = 0x5600 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 634 ∧
      s.regs 10 = codeBuffer then
    some ⟨s.regs 1, s.regs, s.mem⟩
  else respond s

/-- Neither new request was answered before, so every earlier reply is unchanged. -/
theorem respondCode_of_respond (old : respond s = some t) : respondCode s = some t := by
  have none₁ : ¬(s.pc = 0x5500 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 322 ∧
      28 < (s.regs 10).toNat ∧ (s.regs 10).toNat ≤ 10000) := by
    rintro ⟨pc, link, _⟩
    rw [respond, pc, link] at old
    simp (config := { decide := true }) at old
  have none₂ : ¬(s.pc = 0x5600 ∧ s.regs 1 = coreRV64EvalCheckSigBase + 634 ∧
      s.regs 10 = codeBuffer) := by
    rintro ⟨pc, link, _⟩
    rw [respond, pc, link] at old
    simp (config := { decide := true }) at old
  rw [respondCode, ite_eq_right none₁, ite_eq_right none₂, old]

/-- A script code of n bytes needs one allocator reply exactly when n exceeds 28. -/
def CodeSteps (n : Nat) (s t : State) : Prop :=
  (n ≤ 28 ∧ CheckedTrace permissions s t) ∨
  (28 < n ∧ ∃ call back, CheckedTrace permissions s call ∧
    respondCode call = some back ∧ CheckedTrace permissions back t)

/-- A short script code involves no external response. -/
theorem CodeSteps.checked {n : Nat} (h : CodeSteps n s t) (small : n ≤ 28) :
    CheckedTrace permissions s t := by
  rcases h with ⟨_, path⟩ | ⟨large, _⟩
  · exact path
  omega

/-- Checked instructions may precede the storage choice. -/
theorem CodeSteps.prepend {n : Nat} (h : CodeSteps n t u) (path : CheckedTrace permissions s t) :
    CodeSteps n s u := by
  rcases h with ⟨small, rest⟩ | ⟨large, call, back, start, reply, rest⟩
  · exact .inl ⟨small, path.trans rest⟩
  exact .inr ⟨large, call, back, path.trans start, reply, rest⟩

/-- Checked instructions may follow the copy loop. -/
theorem CodeSteps.append {n : Nat} (h : CodeSteps n s t) (path : CheckedTrace permissions t u) :
    CodeSteps n s u := by
  rcases h with ⟨small, rest⟩ | ⟨large, call, back, start, reply, rest⟩
  · exact .inl ⟨small, rest.trans path⟩
  exact .inr ⟨large, call, back, start, reply, rest.trans path⟩

/-- The writes stay in part of the helper frame and, for a long script, the buffer. -/
def CodeFrame (n size : Nat) (m heap : Memory) : Prop :=
  ∀ a k, DisjointRead checkFrame size a k → (28 < n → DisjointRead codeBuffer n a k) →
    readLE heap a k = readLE m a k

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- The state at the branch on the signature version. -/
structure CodeCopied (script : List UInt8) (array bits : Word) (s t : State) : Prop where
  /-- The path contains only checked instructions and the allocator reply. -/
  path : CodeSteps script.length s t
  /-- Control has left the byte loop. -/
  pc : t.pc = coreRV64EvalCheckSigBase + 366
  /-- The helper's saved arguments are still available. -/
  regs : CheckLive array t.regs bits
  /-- Both global registers retain their values. -/
  globals : t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4
  /-- The private object stores the script code. -/
  stored : StoredCode script t.mem
  /-- Every other byte is unchanged. -/
  frame : CodeFrame script.length 120 s.mem t.mem
  /-- The linked image and the original script are intact. -/
  image : ScriptImage script t.mem

private theorem copiedRange {dst : Word} {copied : Memory} (image : ScriptImage script heap)
    (small : script.length ≤ 10000) (fits : dst.toNat + script.length < 2 ^ 64)
    (copy : Core.Copy.Prefix heap copied 0x10000 dst script.length script.length) :
    Core.ScriptRange copied dst (dst + word script.length) script := by
  have view := image.program small
  refine ⟨?_, view.bound, fun i hi => (copy.2 i hi).trans (view.contents i hi)⟩
  rw [BitVec.toNat_add, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := script.length) (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- A script code of at most 28 bytes is copied without an allocation. -/
theorem storeInlineCode (h : s.pc = coreRV64EvalCheckSigBase + 278)
    (image : ScriptImage script s.mem) (regs : CheckLive array s.regs bits)
    (start : s.regs 12 = 0x10000) (stop : s.regs 13 = 0x10000 + word script.length)
    (pos : 0 < script.length) (small : script.length ≤ 28) :
    ∃ t, CodeCopied script array bits s t := by
  have code := image.mapped (by omega) (imageIndex coreRV64EvalCheckSigBase) rfl
    (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨v, ready, site, live, gp, tp, cursor, lengths, changed⟩ :=
    startInlineCode code ex regs start stop pos small
  rw [← h] at ready
  have loaded := image.trace ready
  have obj : codeObject.toNat = checkFrame.toNat + 56 := rfl
  have top : checkFrame.toNat + 120 ≤ 0x8000 ∧ 0x7000 ≤ checkFrame.toNat := by decide
  have base : (0x10000 : Word).toNat = 0x10000 := rfl
  obtain ⟨t, path, done, liveAt, gp', tp', copied⟩ :=
    copyCode (ready.mapped code ex.2) ex live cursor (readable (by omega))
      (writable (by omega) (by omega)) (away (by omega)) pos (by omega)
  rw [← site] at path
  have below : DisjointRead codeObject script.length (checkFrame + 20) 4 := by
    apply away
    have : (checkFrame + 20).toNat = checkFrame.toNat + 20 := rfl
    omega
  have above : DisjointRead codeObject script.length (checkFrame + 84) 4 := by
    apply away
    have : (checkFrame + 84).toNat = checkFrame.toNat + 84 := rfl
    omega
  have at' : codeData script.length = codeObject := ite_eq_left small
  refine ⟨t, .inl ⟨small, ready.trans path⟩, done, liveAt, ⟨gp'.trans gp, tp'.trans tp⟩,
    ⟨by omega, (copied.1 _ _ below).trans lengths.1, ?_, fun _ => by omega, ?_⟩, ?_,
    loaded.trace path⟩
  · rw [codeCount, ite_eq_left small]
    exact (copied.1 _ _ above).trans lengths.2
  · rw [at']
    exact copiedRange loaded (by omega) (by omega) copied
  intro a n gap _
  exact (copied.1 _ _ (gap.storeField 56 script.length (by omega))).trans (changed _ _ gap)

/-- A longer script code moves to a new allocation of exactly its size. -/
theorem storeHeapCode (h : s.pc = coreRV64EvalCheckSigBase + 278)
    (image : ScriptImage script s.mem) (regs : CheckLive array s.regs bits)
    (start : s.regs 12 = 0x10000) (stop : s.regs 13 = 0x10000 + word script.length)
    (large : 28 < script.length) (bound : script.length ≤ 10000) :
    ∃ t, CodeCopied script array bits s t := by
  have code := image.mapped bound (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  have ex := executable .checkSig (by decide +kernel)
  obtain ⟨v, ready, site, link, arg, count, wide, inline, last, live, gp, tp, saved, version,
    changed⟩ := startHeapCode code ex regs start stop large (by omega)
  rw [← h] at ready
  have loaded := image.trace ready
  obtain ⟨call, jump, entry, mem, same⟩ := loaded.malloc bound v.regs
  rw [← site] at jump
  have size : (word script.length).toNat = script.length := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have reply : respondCode call = some (allocate call codeBuffer) := by
    rw [respondCode, ite_eq_left]
    rw [same 1 (by decide) (by decide), same 10 (by decide) (by decide), arg, size]
    exact ⟨entry, link, large, bound⟩
  have resumed : (allocate call codeBuffer).pc = coreRV64EvalCheckSigBase + 322 :=
    (same 1 (by decide) (by decide)).trans link
  have keep : ∀ j, j ≠ 6 → j ≠ 28 → j ≠ 10 → (allocate call codeBuffer).regs j = v.regs j := by
    intro j a b c
    exact (by simp [allocate, put, c] : _ = call.regs j).trans (same j a b)
  have at₀ : (allocate call codeBuffer).mem = v.mem := mem
  have image₁ : ScriptImage script (allocate call codeBuffer).mem := by rw [at₀]; exact loaded
  have from₀ : FromCodeMalloc array bits 0x10000 codeBuffer script.length
      (allocate call codeBuffer).mem (allocate call codeBuffer).regs := by
    rw [at₀]
    exact ⟨rfl, (keep 24 (by decide) (by decide) (by decide)).trans count,
      (keep 25 (by decide) (by decide) (by decide)).trans wide,
      (keep 26 (by decide) (by decide) (by decide)).trans inline,
      (keep 27 (by decide) (by decide) (by decide)).trans last,
      by simpa (disch := decide) only [CheckLive, keep] using live, saved, version⟩
  have code₁ := image₁.mapped bound (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel)
  obtain ⟨w, accept, site₂, live₂, gp₂, tp₂, cursor, lengths, ptr, changed₂⟩ :=
    acceptHeapCode code₁ ex from₀ (by decide) large (by omega)
  rw [← resumed] at accept
  have image₂ := image₁.trace accept
  have base : (0x10000 : Word).toNat = 0x10000 := rfl
  have buf : codeBuffer.toNat = 0x4700000 := rfl
  have pool := poolSpan (p := codeBuffer) (n := script.length) (by omega)
  obtain ⟨t, path, done, liveAt, gp₃, tp₃, copied⟩ :=
    copyCode (image₂.mapped bound (imageIndex coreRV64EvalCheckSigBase) rfl (by decide +kernel))
      ex live₂ cursor (readable (by omega)) (pool.mono fun _ h => h.2) (away (by omega))
      (by omega) (by omega)
  rw [← site₂] at path
  have low {p : Word} {n : Nat} (fit : p.toNat + n ≤ 0x8000) :
      DisjointRead codeBuffer script.length p n := away (by omega)
  have at' : codeData script.length = codeBuffer := ite_eq_right (by omega)
  refine ⟨t, .inr ⟨large, call, _, ready.trans jump, reply, accept.trans path⟩, done, liveAt,
    ⟨gp₃.trans (gp₂.trans ((keep 3 (by decide) (by decide) (by decide)).trans gp)),
      tp₃.trans (tp₂.trans ((keep 4 (by decide) (by decide) (by decide)).trans tp))⟩,
    ⟨bound, (copied.1 _ _ (low (by decide))).trans lengths.1, ?_,
      fun _ => (copied.1 _ _ (low (by decide))).trans ptr, ?_⟩, ?_, image₂.trace path⟩
  · rw [codeCount, ite_eq_right (by omega)]
    exact (copied.1 _ _ (low (by decide))).trans lengths.2
  · rw [at']
    exact copiedRange image₂ bound (by omega) copied
  intro a n gap away'
  have inner : DisjointRead codeBuffer script.length a n := away' large
  exact (copied.1 _ _ inner).trans ((changed₂ _ _ gap).trans ((congrArg
    (fun m => readLE m a n) at₀).trans (changed _ _ gap)))

/-- EvalChecksig stores every nonempty script code of at most 10,000 bytes. -/
theorem storeCode (h : s.pc = coreRV64EvalCheckSigBase + 278)
    (image : ScriptImage script s.mem) (regs : CheckLive array s.regs bits)
    (start : s.regs 12 = 0x10000) (stop : s.regs 13 = 0x10000 + word script.length)
    (pos : 0 < script.length) (bound : script.length ≤ 10000) :
    ∃ t, CodeCopied script array bits s t := by
  by_cases small : script.length ≤ 28
  · exact storeInlineCode h image regs start stop pos small
  exact storeHeapCode h image regs start stop (by omega) bound

end BtcLean.Impl.ISA.RV64.VerifySplitFixture.KeyHash
