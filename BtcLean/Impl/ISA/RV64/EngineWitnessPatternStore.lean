import BtcLean.Impl.ISA.RV64.EngineWitnessPatternHeader

/-!
  # The three checked header stores

  Checked claims:
  * The service return address selects the measured header.
  * The encoded length equals capacity, bypassing growth.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {i : Nat} {sig h : List UInt8} {signature key : Script.Token}
  {body : TxBody} {input : TxIn} {method : UInt8}
  {m heap : Memory} {a s t u v w out : State}

variable {y b d z r x j k l : State} {bytes : List UInt8}
variable {sp buf : Word} {n : Nat} {scratch : Memory}

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
variable {q : Nat → Word}

private theorem patternByte {off pc value : Word} {post : State → Prop}
    (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (fits : off.toNat < 3)
    (next : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding
        (storeLE 1 m (patternPtr + off) value) →
      CheckedArrives permissions ⟨pc, q, storeLE 1 m (patternPtr + off) value⟩ post) :
    DataAccess permissions.writable (patternPtr + off) 1 ∧
      CheckedArrives permissions ⟨pc, q, storeLE 1 m (patternPtr + off) value⟩ post := by
  have write : Span permissions.writable patternPtr 3 :=
    interval (by decide) (fun _ lo hi =>
      .inr ⟨le_trans (by decide) lo, hi.trans_le (by decide)⟩)
  have safe : DisjointRead patternPtr 3 btcdRV64PushEncodingBase btcdRV64PushEncoding.size :=
    separate (by decide) (by decide +kernel) (by decide +kernel)
  exact ⟨Spend.rvSlot write (by decide) fits (by decide) (Nat.mod_one _),
    next (mapped.afterStore 1 value (by
      have gap := safe.storeField off.toNat 1 fits
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at gap
      exact gap))⟩

/-- The linked encoder writes the appropriate length bytes and takes
the branch on sufficient capacity with the complete signature length. -/
theorem fillPattern (mapped : Mapped btcdRV64PushEncodingBase btcdRV64PushEncoding m)
    (ex : TextAccess permissions btcdRV64PushEncodingBase btcdRV64PushEncoding.size)
    (stack : q 2 = patternSP) (ptr : q 10 = patternPtr)
    (cap : readLE m (patternSP + 56) 8 = word (Script.pushEncoding bytes).length)
    (len : readLE m (patternSP + 104) 8 = word bytes.length)
    (limit : bytes.length ≤ 520) :
    CheckedArrives permissions
      ⟨btcdRV64PushEncodingBase + patternLink bytes.length, q, m⟩ (fun t =>
        t.pc = btcdRV64PushEncodingBase + 284 ∧ t.regs 2 = patternSP ∧ t.regs 27 = q 27 ∧
        t.regs 5 = word (signatureHeader bytes).length ∧
        t.regs 6 = word (Script.pushEncoding bytes).length ∧ t.regs 10 = patternPtr ∧
        t.regs 11 = word (Script.pushEncoding bytes).length ∧ t.regs 13 = word bytes.length ∧
        t.mem = patternHeader m bytes.length) := by
  rw [signaturePush_length limit] at cap
  simp only [patternLink, signatureHeader_length limit, signaturePush_length limit, patternHeader]
  have readLen : DataAccess permissions.readable (patternSP + 104) 8 :=
    ⟨by decide, readable (by decide)⟩
  have readCap : DataAccess permissions.readable (patternSP + 56) 8 :=
    ⟨by decide, readable (by decide)⟩
  split_ifs <;> simp_all only [↓reduceIte] <;> rv_block mapped
  all_goals
    simp only [ptr, stack, len]
    try refine ⟨readLen, ?_⟩
    apply patternByte (off := 0) mapped (by decide)
    intro first
    rv_block first
  all_goals
    simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [stack, ptr, DisjointRead.read_store, cap, len]
    try
      refine ⟨readLen, ?_⟩
      apply patternByte (off := 1) first (by decide)
      intro second
      rv_block second
      try
        simp only [ptr]
        apply patternByte (off := 2) second (by decide)
        intro third
        rv_block third
  all_goals
    try simp (disch := exact separate (by decide) (by decide) (by decide)) only
      [stack, DisjointRead.read_store, cap]
    refine ⟨readCap, ?_⟩
  · rw [show 1 + word bytes.length = word (1 + bytes.length) by
      rw [word, word, BitVec.ofNat_add]; rfl, ite_eq_left (by simp)]
    exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩
  · rv_block second
    rw [show 2 + word bytes.length = word (2 + bytes.length) by
      rw [word, word, BitVec.ofNat_add]; rfl, ite_eq_left (by simp)]
    exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩
  · rv_block third
    rw [show 3 + word bytes.length = word (3 + bytes.length) by
      rw [word, word, BitVec.ofNat_add]; rfl, ite_eq_left (by simp)]
    exact ⟨_, .refl, rfl, stack, rfl, rfl, rfl, ptr, rfl, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
