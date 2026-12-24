import BtcLean.Impl.ISA.GoStack
import BtcLean.Impl.ISA.RV64.DeletionState
import BtcLean.Impl.ISA.RV64.GoBox
import BtcLean.Impl.ISA.Spend.ConsensusFlags

/-!
  # The surroundings of the RV64 signature parser

  Before btcd checks a signature, it takes the hash type off the signature,
  checks the encodings and builds a verifier. This module states once what all
  these routines rely on, for an arbitrary stack area.

  Checked claims:
  * The facts pass from a routine to each callee.
  * They survive every step that spares the bytes outside the stack area.
-/

namespace BtcLean.Impl.ISA.RV64.SigParse

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)

/-- All linked code of the parser, and the entries of its two external
calls. -/
def texts : List (Word × Array (BitVec 8)) :=
  [(btcdRV64CheckSignatureEncodingBase, btcdRV64CheckSignatureEncoding),
    (btcdRV64CheckPubKeyEncodingBase, btcdRV64CheckPubKeyEncoding),
    (btcdRV64ConvTTrampolineBase, btcdRV64ConvTTrampoline),
    (btcdRV64ConvTBase, btcdRV64ConvT),
    (btcdRV64ParseBaseSigAndPubkeyBase, btcdRV64ParseBaseSigAndPubkey),
    (btcdRV64ParseBaseSigVerifierBase, btcdRV64ParseBaseSigVerifier),
    (btcdRV64NewBaseSigVerifierBase, btcdRV64NewBaseSigVerifier),
    (btcdRV64ECDSAPubKeyParsesBase, btcdRV64ECDSAPubKeyParses),
    (btcdRV64ECDSASignatureParsesBase, btcdRV64ECDSASignatureParses)]

/-- The data that the parser reads: the descriptor of a script error and the
two words of the error that reports a failed parse. -/
def data : List (Word × Array (BitVec 8)) :=
  [(btcdRV64ScriptErrorTypeBase, btcdRV64ScriptErrorType),
    (btcdRV64ErrECDSAParseBase, btcdRV64ErrECDSAParse)]

/-- The consensus flags as btcd loads them into a register. -/
def flagWord (flags : Script.Flags) : Word := (Spend.btcdFlagWord flags).zeroExtend 64

/-- Bit 6 is DERSIG. The bits of the policy checks are clear. -/
theorem flagWord_bits (flags : Script.Flags) :
    (flagWord flags &&& 64 != 0) = flags.derSig ∧ flagWord flags &&& 128 = 0 ∧
      flagWord flags &&& 2048 = 0 ∧ flagWord flags &&& 32768 = 0 := by
  cases flags
  decide +revert +kernel

/-- The facts of a routine that do not depend on the memory. -/
structure Place (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word) : Prop where
  /-- The frame, the goroutine and the engine are aligned. -/
  aligned : a.sp.toNat % 8 = 0 ∧ (thread + 16).toNat % 8 = 0 ∧ vm.toNat % 8 = 0
  /-- The stack area is available. -/
  held : a.Held p H
  /-- All linked code is executable. -/
  code : ∀ t ∈ texts, TextAccess p t.1 t.2.size

/-- The memory facts of a routine. -/
structure World (p : Permissions) (H : GoHeap) (a : StackArea) (thread vm : Word)
    (flags : Script.Flags) (m : Memory) : Prop where
  /-- The runtime's view of the stack. -/
  used : a.Used H m
  /-- The stack bound of the goroutine. -/
  guard : Span (a.Input p H m) (thread + 16) 8
  /-- The stack has room. -/
  bound : (readLE m (thread + 16) 8).toNat + a.depth ≤ a.sp.toNat
  /-- The write barrier is off. -/
  barrier : Span (a.Input p H m) btcdRV64Barrier 4 ∧ readLE m btcdRV64Barrier 4 = 0
  /-- The script flags of the engine. -/
  flags : Span (a.Input p H m) vm 4 ∧ readLE m vm 4 = flagWord flags
  /-- The data. -/
  data : ∀ t ∈ data, Span (a.Input p H m) t.1 t.2.size ∧ Mapped t.1 t.2 m
  /-- The code. -/
  loaded : ∀ t ∈ texts, Span (H.Safe a.sp m) t.1 t.2.size ∧ Mapped t.1 t.2 m

/-- A list of bytes that the routine reads. -/
def Bytes (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (ptr : Word)
    (bytes : List UInt8) : Prop :=
  Span (a.Input p H m) ptr bytes.length ∧ Stored ptr bytes m

variable {p : Permissions} {H : GoHeap} {a : StackArea} {thread vm ptr : Word}
  {flags : Script.Flags} {m heap : Memory} {k d n spent : Nat} {bytes : List UInt8}

/-- No executable byte lies in the stack area. -/
theorem Place.text (place : Place p H a thread vm) {t : Word × Array (BitVec 8)}
    (mem : t ∈ texts) : Span a.Off t.1 t.2.size :=
  ⟨(place.code t mem).2.1, Deletion.codeApart place.held.write (place.code t mem).2⟩

/-- A callee has its own place. -/
theorem Place.callee (place : Place p H a thread vm) (deep : k + d ≤ a.depth)
    (fits : n ≤ k + a.top) (even : k % 8 = 0) : Place p H (a.callee k d n) thread vm where
  aligned := by
    have low := place.held.deep
    have lined := place.aligned
    refine ⟨?_, lined.2⟩
    change (a.sp - word k).toNat % 8 = 0
    rw [StackArea.below_nat (by omega)]
    omega
  held := place.held.callee deep fits
  code := place.code

/-- The facts pass to a callee. -/
theorem World.callee (world : World p H a thread vm flags m) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    World p H (a.callee k d n) thread vm flags m := by
  have low := held.deep
  have bound := world.bound
  have wide {b : Word} {l : Nat} (h : Span (a.Input p H m) b l) :
      Span ((a.callee k d n).Input p H m) b l := h.mono fun _ h => h.callee held deep fits
  exact {
    used := world.used.callee held (by omega) fits
    guard := wide world.guard
    bound := by
      change _ + d ≤ (a.sp - word k).toNat
      rw [StackArea.below_nat (by omega)]
      omega
    barrier := ⟨wide world.barrier.1, world.barrier.2⟩
    flags := ⟨wide world.flags.1, world.flags.2⟩
    data := fun t mem => ⟨wide (world.data t mem).1, (world.data t mem).2⟩
    loaded := fun t mem => ⟨(world.loaded t mem).1.mono fun _ safe =>
      held.safe safe (by omega), (world.loaded t mem).2⟩ }

/-- Every step keeps the facts. -/
theorem World.after (world : World p H a thread vm flags m) (place : Place p H a thread vm)
    (step : a.Step H spent m heap) : World p H a thread vm flags heap := by
  have wide {b : Word} {l : Nat} (h : Span (a.Input p H m) b l) :
      Span (a.Input p H heap) b l := h.mono fun _ h => h.after step
  exact {
    used := world.used.after step
    guard := wide world.guard
    bound := by rw [step.read world.guard]; exact world.bound
    barrier := ⟨wide world.barrier.1, (step.read world.barrier.1).trans world.barrier.2⟩
    flags := ⟨wide world.flags.1, (step.read world.flags.1).trans world.flags.2⟩
    data := fun t mem => ⟨wide (world.data t mem).1, fun i hi =>
      (step.byte ((world.data t mem).1.2 i hi)).trans ((world.data t mem).2 i hi)⟩
    loaded := fun t mem => by
      obtain ⟨span, image⟩ := world.loaded t mem
      exact ⟨span.mono fun _ safe => safe.grown step.grown, fun i hi =>
        (step.kept _ (span.2 i hi) ((place.text mem).2 i hi)).trans (image i hi)⟩ }

/-- Bytes stay readable for a callee. -/
theorem Bytes.callee (h : Bytes p H a m ptr bytes) (held : a.Held p H)
    (deep : k + d ≤ a.depth) (fits : n ≤ k + a.top) :
    Bytes p H (a.callee k d n) m ptr bytes :=
  ⟨h.1.mono fun _ h => h.callee held deep fits, h.2⟩

/-- Every step keeps the bytes. -/
theorem Bytes.after (h : Bytes p H a m ptr bytes) (step : a.Step H spent m heap) :
    Bytes p H a heap ptr bytes :=
  ⟨h.1.mono fun _ h => h.after step, fun i hi => (step.byte (h.1.2 i hi)).trans (h.2 i hi)⟩

end BtcLean.Impl.ISA.RV64.SigParse
