import BtcLean.Impl.ISA.MultisigSigns
import BtcLean.Impl.ISA.RV64.MultisigAsking
import BtcLean.Impl.ISA.RV64.MultisigDigest
import BtcLean.Impl.ISA.RV64.MultisigVerify
import BtcLean.Impl.ISA.RV64.SegwitGiven
import BtcLean.Impl.ISA.Spend.MultisigPass

/-!
  # The signature hash of a pair in btcd's RV64 opcodeCheckMultiSig

  For a legacy script the walk calls calcSignatureHash. For a version-zero
  witness program it calls calcWitnessSignatureHashRaw with the cached hashes
  and the amount from the engine.

  Checked claims:
  * The walk gets the signature hash of the Script rule in both modes.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Mode Seen Signs)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp keys sigs src : Word} {depth cap : Nat} {c : Call} {cur : SigParse.Cursor}
  {index e cost wireFee i j : Nat} {flags : Script.Flags} {ctx : SpendContext}
  {script code : List UInt8} {start : Memory} {recs : List Word} {key sig : Item} {s : State}
  {method : UInt8} {l : List (Nat × Word)}

/-- Go widens the hash type to 32 bits. -/
private theorem method_wide (method : UInt8) :
    method.toBitVec.zeroExtend 64 = method.toUInt32.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have small := method.toBitVec.isLt
  rw [UInt8.toBitVec_toUInt32]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

/-- The call of the BIP143 signature hash returns the hash. -/
theorem witness_run (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost l s.mem)
    (inner : FrameWords.Inner l 72 648 = true) (signs : Signs ctx c index start)
    (given : ∃ d, 576 + d ≤ depth ∧ SegwitGiven p lib H d wireFee I ctx c.vm start)
    (other : ¬WitnessScriptCode.KeyHash code) (pc : s.pc = btcdRV64WitnessSignatureHashBase)
    (back : s.regs 1 = btcdRV64OpCheckMultiSigBase + 2080) (stack : s.regs 2 = sp)
    (thread : s.regs 27 = c.thread)
    (args : s.regs 10 = src ∧ s.regs 11 = word code.length ∧ s.regs 12 = word cap ∧
      s.regs 13 = readLE start (c.vm + 96) 8 ∧ s.regs 14 = method.toBitVec.zeroExtend 64 ∧
      s.regs 15 = c.vm + 8 ∧ s.regs 16 = word index ∧ s.regs 17 = readLE start (c.vm + 416) 8)
    (room : cost + SegwitHash.cost H wireFee ≤ H.room start) :
    Served p lib (fun t => (t.pc = btcdRV64OpCheckMultiSigBase + 2080 ∧ t.regs 2 = sp ∧
        t.regs 27 = c.thread) ∧
      Walked p H I sp depth c flags start keys sigs recs src cap code
        (cost + SegwitHash.cost H wireFee) l t.mem ∧
      (t.regs 11 = 32 ∧ t.regs 12 = 32 ∧ t.regs 13 = 0) ∧
      Deletion.Stored (t.regs 10) (Spend.ecdsaMessage ctx .witnessV0 code method).val t.mem ∧
      Source p H ⟨sp, depth, 648⟩ t.mem (t.regs 10) 32) s := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := args
  obtain ⟨d, deep, given⟩ := given
  have f := h.paused.frame
  have used := h.paused.grown.room
  have g : GoFrame p H ⟨s.regs 2, depth, 72⟩ (s.regs 27) I start s.mem := by
    rw [stack, thread]
    exact f.enter (d := depth) (top := 72) le_rfl (show 72 ≤ 648 by decide)
  have lends {x : Word} (seen : Seen p I x) : Reads p H ⟨s.regs 2, depth, 72⟩ s.mem x :=
    ⟨seen.1, g.safe x seen.2, g.off x seen.2⟩
  have same : ∀ x, Seen p I x → s.mem x = start x := fun x seen => g.same x seen.2
  obtain ⟨tx, body, count, -⟩ := env.tx_same (size := code.length) f
  have small := h.coded.small
  have wide := h.coded.room
  refine (SegwitHash.digest_run (i := index) (code := code)
    (v := ⟨c.vm + 8, method.toUInt32, readLE start (c.vm + 96) 8, word index, src,
      word code.length, word cap, readLE start (c.vm + 416) 8⟩)
    pc (by rw [back]; decide) g given.tools deep
    ⟨a0, a1, a2, a3, a4.trans (method_wide method), a5, a6, a7⟩ ?_ h.coded.bytes
    ⟨rfl, by change _ ≤ (word _).toNat; rw [word, BitVec.toNat_ofNat]; omega,
      by change (word _).toNat < _; rw [word, BitVec.toNat_ofNat]; omega, by omega⟩
    (tx.mono fun _ => lends) (env.sized.kept same env.tx)
    (Legacy.aligned_after same env.tx env.lined)
    ⟨rfl, by change _ < Spend.TxRead.count s.mem (c.vm + 8 + 8); rw [count]; exact signs.2.2⟩
    ?_ other (given.cached _ (by omega)) (by omega)).mono
    fun t ⟨back', ⟨t11, t12, t13⟩, ⟨read, free, live⟩, stored, effect⟩ => ?_
  · rw [stack]
    exact h.coded.source.enter f le_rfl (show 72 ≤ 648 by decide)
  · have moved := given.hashes.now (fun _ => lends) same
    change CachedHashes _ _ _ (Spend.TxRead.body s.mem (c.vm + 8))
    rwa [body, ← signs.1]
  rw [stack] at effect
  have spent : GoSpent H sp [(sp + word 8, 64)] (SegwitHash.cost H wireFee) s.mem t.mem :=
    ⟨effect.grown, effect.kept⟩
  refine ⟨⟨back'.1.trans back, back'.2.1.trans stack, back'.2.2.trans thread⟩,
    h.call frame spent inner (by decide), ⟨t11, t12, t13⟩, ?_, read, ⟨read.1, fun i hi => ?_⟩,
    read.1, fun i hi => ?_⟩
  · dsimp only at stored
    rw [body, ← signs.1, ← signs.2.1, given.amount] at stored
    exact stored
  · exact GoHeap.fresh_safe f.used.whole (free i hi) (live i hi)
  exact f.used.free_off f.held (free i hi)

/-- From the parsed key to the signature hash. -/
theorem Walked.digest
    (h : Walked p H I sp depth c flags start keys sigs recs src cap code cost
      (holdWords c keys sigs src cap code.length i j key sig) s.mem)
    (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script) (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 576 + d ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash code)
    (parses : Spend.Parses code) (pc : s.pc = btcdRV64OpCheckMultiSigBase + 1954)
    (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread) (good : s.regs 10 &&& 0xff = 1)
    (kind : readLE s.mem (sp + 84) 4 = method.toBitVec.zeroExtend 64)
    (room : cost + digestCost H S wireFee c code.length start ≤ H.room start)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S) :
    Served p lib (fun t => (t.pc = btcdRV64OpCheckMultiSigBase + 2110 ∧ t.regs 2 = sp ∧
        t.regs 27 = c.thread) ∧
      Walked p H I sp depth c flags start keys sigs recs src cap code
        (cost + digestCost H S wireFee c code.length start)
        (holdWords c keys sigs src cap code.length i j key sig) t.mem ∧
      (t.regs 11 = 32 ∧ t.regs 12 = 32) ∧
      Deletion.Stored (t.regs 10) (Spend.ecdsaMessage ctx c.version code method).val t.mem ∧
      Source p H ⟨sp, depth, 648⟩ t.mem (t.regs 10) 32) s := by
  obtain ⟨_, r, m⟩ := s
  dsimp only at h pc stack thread good kind
  subst pc
  have f := h.paused.frame
  have seat := env.seat f frame
  have fewer := h.pick (q := passWords c keys sigs src cap code.length i j) rfl
  have kept := kept_of fewer.paused.words
  have high (off : Nat) (fits : off + 8 ≤ 56) :
      readLE m (c.vm + 384 + BitVec.ofNat 64 off) 8 =
        readLE start (c.vm + 384 + BitVec.ofNat 64 off) 8 :=
    f.read (env.fixed.2.2.field off 8 fits)
  have program : readLE m (c.vm + 392) 8 = readLE start (c.vm + 392) 8 := by
    simpa [BitVec.add_assoc] using high 8 (by decide)
  have version : readLE m (c.vm + 384) 8 = readLE start (c.vm + 384) 8 := by
    simpa using high 0 (by decide)
  have amount : readLE m (c.vm + 416) 8 = readLE start (c.vm + 416) 8 := by
    simpa [BitVec.add_assoc] using high 32 (by decide)
  have low (off : Nat) (fits : off + 8 ≤ 296) :
      readLE m (c.vm + BitVec.ofNat 64 off) 8 = readLE start (c.vm + BitVec.ofNat 64 off) 8 :=
    f.read (env.fixed.1.field off 8 fits)
  have idx : readLE m (c.vm + 72) 8 = word index := (low 72 (by decide)).trans env.index
  have mode := env.mode
  unfold Mode at mode
  unfold digestCost Call.version at *
  cases segwitKind : c.witness with
  | false =>
    rw [segwitKind] at mode room
    refine Served.block (askDigest (r := r) seat stack kept good (program.trans mode) idx kind)
      fun u ⟨pc4, link4, sp4, g4, b0, b1, b2, b3, b4, b5, mem4⟩ => ?_
    rw [← mem4] at h
    refine (digest_run env frame h rfl pc4 link4 sp4 (g4.trans thread) ⟨b0, b1, b2⟩ b3 b4 b5
      parses signs.2.2 room moves alloc make copies hashes).mono
      fun t ⟨⟨run, walked, _⟩, size, stored, source⟩ => ⟨run, walked, size, ?_, source⟩
    rw [← signs.1, ← signs.2.1] at stored
    exact stored
  | true =>
    rw [segwitKind] at mode room
    have ⟨given, other⟩ := segwit segwitKind
    have present : readLE start (c.vm + 96) 8 ≠ 0 := given.elim fun _ h => h.2.present
    refine Served.block (askWitness (r := r) seat stack kept good (program ▸ mode.1)
      (version.trans mode.2) (low 96 (by decide)) present idx amount kind)
      fun u ⟨pc4, link4, sp4, g4, args, mem4⟩ => ?_
    rw [← mem4] at h
    refine (witness_run env frame h rfl signs given other pc4 link4 sp4 (g4.trans thread) args
      room).bind fun ⟨_, r5, m5⟩ ⟨⟨pc5, sp5, g5⟩, h5, ⟨t11, t12, t13⟩, stored, source⟩ => ?_
    dsimp only at pc5 sp5 g5 h5 t11 t12 t13 stored source
    subst pc5
    refine Served.block (passWitness (r := r5) (env.seat h5.paused.frame frame) sp5 t13)
      fun v ⟨pc6, sp6, g6, v10, v11, v12, mem6⟩ => .done ?_
    rw [mem6, v10, v11, v12]
    exact ⟨⟨pc6, sp6, g6.trans g5⟩, h5, ⟨t11, t12⟩, stored, source⟩

end BtcLean.Impl.ISA.RV64.Multisig
