import BtcLean.Impl.ISA.X86.DoubleHashRun
import BtcLean.Impl.ISA.X86.OpCheckSigCalls
import BtcLean.Impl.ISA.X86.OpCheckSigRun

/-!
  # The x86-64 signature hash and CHECKSIG from linked machine code

  The theorems on calcSignatureHash and opcodeCheckSig leave the double hash
  to a contract. The contract is proved from the linked code. This module
  removes it and derives all nested needs from one image and one list of
  library calls.

  Checked claims:
  * calcSignatureHash returns the legacy signature hash for every script code,
    transaction, input and hash type. The preimage is serialized and hashed by
    the linked code.
  * opcodeCheckSig answers what the Script rule for one ECDSA signature check
    says, for every signature, key and legacy script.
-/

namespace BtcLean.Impl.ISA.X86.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Script.Sighash
open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.Spend (checkSigAnswer)
open BtcLean.Impl.ISA.Spend.TxRead (body count Spans Sized)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.SigParse (Args)

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link : Word}
  {depth d fee shaFee checkFee askFee index : Nat} {I : Word → Prop} {start : Memory}
  {q : Args} {cur : Cursor} {flags : Script.Flags} {script sig key : List UInt8} {s : State}
  {ctx : SpendContext} {C : Word → Prop}

/-- What the double hash needs. -/
theorem Calls.hash (calls : Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) : DoubleHash.Needs p lib H d shaFee I start where
  lends := {
    user := image.user
    code := image.writers
    calls := calls.sha
    outer := image.lenders
    pool := calls.pool
    slices := calls.slices
    byte := image.data _ (by simp [tables])
    cell := image.cell }
  tags := ⟨image.user, image.tags, image.orders⟩
  code := image.driver
  data := image.types
  makes := calls.makes

/-- What calcSignatureHash needs below its frame. -/
theorem Calls.legacy (calls : Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) :
    Legacy.Needs p lib H (696 + d) (DoubleHash.cost H shaFee) I start where
  code := image.code _ (by simp [texts])
  filter := ⟨496 + d, by omega, {
    user := image.user
    code := image.code _ (by simp [texts])
    next := image.code _ (by simp [texts])
    move := image.code _ (by simp [texts])
    make := image.lenders _ (by simp [Wire.lendTexts])
    type := image.data _ (by simp [tables])
    tables := image.opcodes
    copies := calls.copies
    slices := ⟨d, by omega, calls.slices⟩
    deep := by omega }⟩
  clone := ⟨d, by omega, {
    user := image.user
    code := image.code _ (by simp [texts])
    make := image.lenders _ (by simp [Wire.lendTexts])
    types := fun k mem => image.data _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [tables])
    flag := image.opcodes
    slices := calls.slices }⟩
  make := image.driver _ (by simp [HashDriver.texts])
  type := image.data _ (by simp [tables])
  makes := ⟨d, by omega, calls.makes⟩
  driver := image.driver _ (by simp [HashDriver.texts])
  hashes := ⟨688 + d, by omega, DoubleHash.hashes_run (calls.hash image) le_rfl⟩

/-- What the opcode needs below its frame. -/
theorem Calls.needs (calls : Calls p lib H d fee shaFee checkFee askFee I start C)
    (image : Image p I start) (deep : 1144 + d ≤ depth) :
    Needs p lib H depth fee (DoubleHash.cost H shaFee) checkFee askFee I start C where
  code := image.code _ (by simp [texts])
  build := ⟨72 + d, by omega, {
    constructor := image.code _ (by simp [texts])
    verifier := image.code _ (by simp [texts])
    parser := {
      code := image.code _ (by simp [texts])
      checks := ⟨d, by omega, {
        user := image.user
        signature := image.code _ (by simp [texts])
        key := image.code _ (by simp [texts])
        convert := image.code _ (by simp [texts])
        type := image.data _ (by simp [tables])
        boxes := calls.boxes }⟩
      keyCode := image.code _ (by simp [texts])
      sigCode := image.code _ (by simp [texts])
      error := image.data _ (by simp [tables])
      keys := ⟨d, by omega, calls.keys⟩
      signatures := ⟨d, by omega, calls.signatures⟩ } }⟩
  dispatch := image.code _ (by simp [texts])
  verify := ⟨944 + d, by omega, {
    code := image.code _ (by simp [texts])
    remove := ⟨16 + d, by omega, {
      code := image.code _ (by simp [texts])
      build := image.code _ (by simp [texts])
      delete := {
        user := image.user
        code := image.code _ (by simp [texts])
        next := image.code _ (by simp [texts])
        move := image.code _ (by simp [texts])
        make := image.lenders _ (by simp [Wire.lendTexts])
        equal := image.code _ (by simp [texts])
        body := image.code _ (by simp [texts])
        type := image.data _ (by simp [tables])
        copies := calls.copies
        compares := calls.compares
        slices := ⟨d, by omega, calls.slices⟩
        deep := by omega } }⟩
    digest := ⟨696 + d, by omega, calls.legacy image⟩
    user := image.user
    dispatch := image.code _ (by simp [texts])
    check := ⟨120 + d, by omega, calls.checks {
      user := image.user
      dispatch := image.code _ (by simp [texts])
      check := image.code _ (by simp [texts])
      verify := image.code _ (by simp [texts])
      verifies := calls.verifies }⟩ }⟩
  make := image.driver _ (by simp [HashDriver.texts])
  type := image.data _ (by simp [tables])
  targets := ⟨d, by omega, calls.targets⟩
  ask := image.code _ (by simp [texts])
  pointer := image.data _ (by simp [tables])
  classifies := ⟨d, by omega, calls.classifies⟩

/-- calcSignatureHash returns the legacy signature hash. -/
theorem signatureHash_linked {code : List UInt8} {method : UInt8} {src tx : Word} {cap : Nat}
    (enter : GoEnter p H depth 56 btcdAMD64CalcSignatureHashBase btcdAMD64CalcSignatureHash I
      start s)
    (calls : Calls p lib H d fee shaFee checkFee askFee I start C) (image : Image p I start)
    (deep : 936 + d ≤ depth)
    (given : Separators.Given p H ⟨s.regs 4, depth, 56⟩ s.mem src code cap) (ptr : s.regs 0 = src)
    (len : s.regs 3 = word code.length) (capAt : s.regs 1 = word cap)
    (kind : (s.regs 7).truncate 32 = Legacy.kindOf method) (txAt : s.regs 6 = tx)
    (indexAt : s.regs 8 = word index)
    (spans : Spans (Reads p H ⟨s.regs 4, depth, 56⟩ s.mem) s.mem tx) (sized : Sized s.mem tx)
    (valid : index < count s.mem (tx + 8)) (cached : writerAssert.Cached p H s.mem)
    (room : Legacy.charge H (DoubleHash.cost H shaFee) code.length s.mem tx ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧
      Legacy.Hashed p H (legacyBody code (body s.mem tx) index method.toUInt32) t.regs s.mem
        t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)]
        (Legacy.charge H (DoubleHash.cost H shaFee) code.length s.mem tx) s.mem t.mem) s :=
  Legacy.calcSignatureHash_run enter (calls.legacy image) (by omega) given ptr len capAt kind txAt
    indexAt spans sized valid cached room

/-- opcodeCheckSig reaches the answer of the Script rule for one ECDSA
signature check. -/
theorem checkSig_linked (entry : Entry sp g q sig s)
    (h : Kept p H layout sp g depth I start s.mem (popped q link key) 0 s.mem)
    (calls : Calls p lib H d fee shaFee checkFee askFee I start C) (image : Image p I start)
    (deep : 1144 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (given : Given p H ⟨sp, depth, layout.top⟩ s.mem q cur flags script sig key index C)
    (tx : body s.mem (q.vm + 8) = ctx.tx.body) (at_ : index = ctx.index)
    (room : checkCost H fee (DoubleHash.cost H shaFee) checkFee askFee q cur script sig s.mem ≤
      H.room s.mem) :
    Served p lib (Answered p H sp g depth I start s.mem q link flags sig
      (checkSigAnswer flags ctx .base (script.drop cur.sep) sig key)
      (checkCost H fee (DoubleHash.cost H shaFee) checkFee askFee q cur script sig s.mem)) s :=
  checkSig_run entry h (calls.needs image deep) canonical given tx at_ room

end BtcLean.Impl.ISA.X86.OpCheckSig
