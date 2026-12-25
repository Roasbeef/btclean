import BtcLean.Impl.ISA.X86.LegacyRun
import BtcLean.Impl.ISA.X86.MultisigParse

/-!
  # The key of a pair in btcd's opcodeCheckMultiSig on x86-64

  With a parsed signature the walk checks the encoding of the key, parses the
  key, asks for the signature hash and checks the signature.

  Checked claims:
  * Each straight run of these instructions ends at the stated address with the
    stated registers and memory.
  * After the check the counters say whether the key signed.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Multisig (Call Item)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {H : GoHeap} {I : Word → Prop} {sp g rec : Word}
  {depth index : Nat} {c : Call} {i j cost : Nat} {start first : Memory} {t : Taken}
  {key sig : Item} {s : State} {hashes amount : Word}
  {kind : BitVec 32} {w : Nat → Word} {l : Segwit.Fields}

/-- The walk asks for the encoding of the key. -/
theorem askKeyEncoding (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2893) sp g s) (r10 : s.regs 10 = key.ptr) :
    CheckedArrives p s fun u => Enters btcdAMD64CheckPubKeyEncodingBase (here + 2925) sp g s.mem u ∧
      u.regs 0 = c.vm ∧ u.regs 1 = word key.bytes.length := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 632 8 c.vm, known% h 192 8 (word key.bytes.length),
    known% h 200 8 (word key.cap), r10]
  exact ⟨h.get user 632 8 (by decide), h.get user 192 8 (by decide), h.get user 200 8 (by decide),
    h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- An empty signature matches no key. The walk still asks for the encoding of
the key. -/
theorem askEmpty (h : Kept p H layout sp g depth I start first
      (passWords c t i j ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 3518) sp g s)
    (r0 : s.regs 0 = word key.bytes.length) :
    CheckedArrives p s fun u => Enters btcdAMD64CheckPubKeyEncodingBase (here + 3540) sp g s.mem u ∧
      u.regs 0 = c.vm ∧ u.regs 1 = word key.bytes.length := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [known% h 632 8 c.vm, r0]
  exact ⟨h.get user 632 8 (by decide),
    h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl⟩

/-- The encoding of the key is good. -/
theorem passEmpty (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (run : Runs (here + 3540) sp g s)
    (good : s.regs 0 = 0) :
    CheckedArrives p s fun u => Runs (here + word 3549) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 3549 run [good]
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- The encoding of the key is good, so the walk parses the key. -/
theorem askKeyParse (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2925) sp g s) (good : s.regs 0 = 0) :
    CheckedArrives p s fun u => Enters btcdAMD64ECDSAPubKeyParsesBase (here + 2963) sp g s.mem u ∧
      u.regs 0 = key.ptr ∧ u.regs 3 = word key.bytes.length ∧ u.regs 1 = word key.cap := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 328 8 key.ptr, known% h 192 8 (word key.bytes.length),
    known% h 200 8 (word key.cap)]
  exact ⟨h.get user 328 8 (by decide), h.get user 192 8 (by decide), h.get user 200 8 (by decide),
    h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl⟩

/-- The key does not parse. -/
theorem badKey (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (run : Runs (here + 2963) sp g s)
    (bad : (s.regs 0).truncate 8 = (0 : BitVec 8)) :
    CheckedArrives p s fun u => Runs (here + word 2967) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 2967 run [bad]
  rw [ite_eq_right (by decide)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- The key parses, so the walk asks for the signature hash. -/
theorem askDigest (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2963) sp g s)
    (good : (s.regs 0).truncate 8 = (1 : BitVec 8))
    (version : UserSpan p.readable (c.vm + 392) 8 ∧ readLE s.mem (c.vm + 392) 8 = 0)
    (place : UserSpan p.readable (c.vm + 72) 8 ∧ readLE s.mem (c.vm + 72) 8 = word index) :
    CheckedArrives p s fun u => Enters btcdAMD64CalcSignatureHashBase (here + 3217) sp g s.mem u ∧
      u.regs 0 = t.src ∧ u.regs 3 = word t.code.length ∧ u.regs 1 = word t.cap ∧
      (u.regs 7).truncate 32 = kind ∧ u.regs 6 = c.vm + 8 ∧ u.regs 8 = word index := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_left (by decide)]
  go_step text run [known% h 632 8 c.vm, version.2]
  refine ⟨h.get user 632 8 (by decide), version.1, ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run [place.2, known% h 304 8 t.src, known% h 144 8 (word t.code.length),
    known% h 152 8 (word t.cap), known% h 68 4 (kind.zeroExtend 64)]
  exact ⟨place.1, h.get user 304 8 (by decide), h.get user 144 8 (by decide),
    h.get user 152 8 (by decide), h.get user 68 4 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    by simp [put_apply], rfl, rfl⟩

/-- In a witness program the walk asks for the BIP143 signature hash. -/
theorem askWitness (h : Kept p H layout sp g depth I start first
      (holdWords c t i j key sig kind ++ buffers w) cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + 2963) sp g s)
    (good : (s.regs 0).truncate 8 = (1 : BitVec 8))
    (program : UserSpan p.readable (c.vm + 392) 8 ∧ readLE s.mem (c.vm + 392) 8 ≠ 0)
    (version : UserSpan p.readable (c.vm + 384) 8 ∧ readLE s.mem (c.vm + 384) 8 = 0)
    (place : UserSpan p.readable (c.vm + 72) 8 ∧ readLE s.mem (c.vm + 72) 8 = word index)
    (cache : UserSpan p.readable (c.vm + 96) 8 ∧ readLE s.mem (c.vm + 96) 8 = hashes)
    (present : hashes ≠ 0)
    (value : UserSpan p.readable (c.vm + 416) 8 ∧ readLE s.mem (c.vm + 416) 8 = amount) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64WitnessSignatureHashBase (here + 3162) sp g s.mem u ∧
        u.regs 0 = t.src ∧ u.regs 3 = word t.code.length ∧ u.regs 1 = word t.cap ∧
        u.regs 7 = hashes ∧ u.regs 6 = kind.zeroExtend 64 ∧ u.regs 8 = c.vm + 8 ∧
        u.regs 9 = word index ∧ u.regs 10 = amount := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [good]
  rw [ite_eq_left (by decide)]
  go_step text run [known% h 632 8 c.vm]
  refine ⟨h.get user 632 8 (by decide), program.1, ?_⟩
  rw [ite_eq_right (by simpa using program.2)]
  go_step text run [version.2]
  refine ⟨version.1, ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [cache.2]
  refine ⟨cache.1, ?_⟩
  rw [ite_eq_left (by simpa using present)]
  go_step text run [place.2, value.2, known% h 304 8 t.src, known% h 144 8 (word t.code.length),
    known% h 152 8 (word t.cap), known% h 68 4 (kind.zeroExtend 64)]
  exact ⟨place.1, value.1, h.get user 304 8 (by decide), h.get user 144 8 (by decide),
    h.get user 152 8 (by decide), h.get user 68 4 (by decide), h.below user deep,
    by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl,
    rfl, by simp [put_apply], rfl, rfl, rfl⟩

/-- The BIP143 signature hash has no error. -/
theorem passWitness (h : Kept p H layout sp g depth I start first l cost s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (run : Runs (here + 3162) sp g s)
    (good : s.regs 7 = 0) :
    CheckedArrives p s fun u => Runs (here + 3217) sp g u ∧
      (∀ k ∈ [0, 1, 3], u.regs k = s.regs k) ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text 3217 run [good]
  rw [ite_eq_left (by decide)]
  refine ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩,
    fun k mem => ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> rfl

/-- The walk notes the verdict in its counters. -/
theorem judged {ok : Bool} (h : Kept p H layout sp g depth I start first (passWords c t i j) cost
      s.mem)
    (code : Linked p I start (here, btcdAMD64OpCheckMultiSig)) (user : Canonical p)
    (run : Runs (here + 3423) sp g s) (more : i < c.sigs.length)
    (bit : (s.regs 0).truncate 8 = (if ok then 1 else 0 : BitVec 8)) :
    CheckedArrives p s fun u => (Runs (here + 2217) sp g u ∧
      Counters c t (if ok then i + 1 else i) (c.keys.length - j) u.regs ∧ u.regs 7 = word j) ∧
        u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have less : word (c.sigs.length - i) - 1 = word (c.sigs.length - (i + 1)) := by
    rw [show c.sigs.length - i = c.sigs.length - (i + 1) + 1 by omega, ← word_succ,
      BitVec.add_sub_cancel]
  refine from_pc run.pc ?_
  cases ok
  · go_step text run [bit]
    rw [ite_eq_left (by decide)]
    go_step text 2217 run [known% h 184 8 (word j), known% h 216 8 (word (c.keys.length - j)),
      known% h 112 8 (word c.sigs.length), known% h 280 8 t.sigs,
      known% h 168 8 (word c.keys.length), known% h 320 8 t.keys, known% h 128 8 (word i),
      known% h 208 8 (word (c.sigs.length - i))]
    exact ⟨h.get user 128 8 (by decide), h.get user 208 8 (by decide), h.get user 184 8 (by decide),
      h.get user 216 8 (by decide), h.get user 112 8 (by decide), h.get user 280 8 (by decide),
      h.get user 168 8 (by decide), h.get user 320 8 (by decide), by dsimp only; decide, _, .refl,
      ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
      rfl⟩
  go_step text run [bit]
  rw [ite_eq_right (by decide)]
  go_step text run [known% h 128 8 (word i), known% h 208 8 (word (c.sigs.length - i)), less,
    word_succ]
  refine ⟨h.get user 128 8 (by decide), h.get user 208 8 (by decide), ?_⟩
  go_step text 2217 run [known% h 184 8 (word j), known% h 216 8 (word (c.keys.length - j)),
    known% h 112 8 (word c.sigs.length), known% h 280 8 t.sigs,
    known% h 168 8 (word c.keys.length), known% h 320 8 t.keys]
  exact ⟨h.get user 184 8 (by decide), h.get user 216 8 (by decide), h.get user 112 8 (by decide),
    h.get user 280 8 (by decide), h.get user 168 8 (by decide), h.get user 320 8 (by decide),
    by dsimp only; decide, _, .refl,
    ⟨⟨rfl, run.stack, run.thread, run.low, run.high⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
    rfl⟩

end BtcLean.Impl.ISA.X86.Multisig
