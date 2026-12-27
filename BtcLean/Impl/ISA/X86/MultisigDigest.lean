import BtcLean.Impl.ISA.X86.MultisigJudged
import BtcLean.Impl.ISA.X86.SegwitDigest
import BtcLean.Impl.ISA.X86.SegwitGiven

/-!
  # The signature hash of a pair in btcd's opcodeCheckMultiSig on x86-64

  For a legacy script the walk calls calcSignatureHash. For a version-zero
  witness program it calls calcWitnessSignatureHashRaw with the cached hashes
  and the amount from the engine.

  Checked claims:
  * The walk gets the signature hash of the Script rule in both modes.
-/

namespace BtcLean.Impl.ISA.X86.Multisig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Call Item Mode Signs)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.SigParse (Cursor)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {C : Word → Prop} {sp : Word}
  {depth i j index cost fee hashFee checkFee wireFee : Nat} {c : Call} {cur : Cursor}
  {flags : Script.Flags} {ctx : SpendContext} {script : List UInt8} {start first m : Memory}
  {t : Taken} {key sig : Item} {s u : State} {method : UInt8}

/-- The call of the BIP143 signature hash returns the hash. -/
theorem digestedWitness
    (h : Walked p H I sp depth c flags start first t cost
      (holdWords c t i j key sig (Legacy.kindOf method)) m)
    (env : Env p I c cur index flags script start C) (deep : 8 ≤ depth)
    (signs : Signs ctx c index start)
    (given : ∃ d, 8 + (600 + d) ≤ depth ∧ SegwitGiven p lib H d wireFee I ctx c.vm start)
    (other : ¬WitnessScriptCode.KeyHash t.code)
    (cached : writerAssert.Cached p H first)
    (enters : Enters btcdAMD64WitnessSignatureHashBase (here + 3162) sp c.thread m u)
    (args : u.regs 0 = t.src ∧ u.regs 3 = word t.code.length ∧ u.regs 1 = word t.cap ∧
      u.regs 7 = readLE start (c.vm + 96) 8 ∧ u.regs 6 = (Legacy.kindOf method).zeroExtend 64 ∧
      u.regs 8 = c.vm + 8 ∧ u.regs 9 = word index ∧ u.regs 10 = readLE start (c.vm + 416) 8)
    (room : cost + SegwitHash.cost H wireFee ≤ H.room first) :
    Served p lib (fun v =>
      (Runs (here + 3162) sp c.thread v ∧ v.regs 7 = 0 ∧ v.regs 3 = 32 ∧ v.regs 1 = 32) ∧
      Digested p H sp depth (v.regs 0) (Spend.ecdsaMessage ctx .witnessV0 t.code method).val
        v.mem ∧
      Walked p H I sp depth c flags start first t (cost + SegwitHash.cost H wireFee)
        (holdWords c t i j key sig (Legacy.kindOf method)) v.mem) u := by
  obtain ⟨u0, u3, u1, u7, u6, u8, u9, u10⟩ := args
  obtain ⟨e, fits, given⟩ := given
  have tools := given.tools
  have k := h.paused.begin
  have k0 := k.entered enters deep
  have used := h.paused.grown.room
  have left := k0.effect.grown.room
  obtain ⟨tx, sized, body, count, -⟩ := env.tx_now (H := H) k0.frame
  have lends {x : Word} (r : Reads p H ⟨sp, depth, layout.top⟩ u.mem x) :
      Reads p H ⟨u.regs 4, 600 + e, 72⟩ u.mem x := k0.lends enters fits (by decide) r
  have small := h.coded.small
  have cap := h.coded.room
  refine (SegwitHash.digest_run (i := index) (code := t.code)
    (v := ⟨c.vm + 8, method.toUInt32, readLE start (c.vm + 96) 8, word index, t.src,
      word t.code.length, word t.cap, readLE start (c.vm + 416) 8⟩)
    (enters.enter k.frame (tools.texts _ (by simp [SegwitHash.texts])) fits (by decide)
      (by decide)) tools le_rfl ⟨u0, u3, u1, u7, u6, u8, u9, u10⟩
    (k.passes enters fits (by decide) h.coded.source)
    (k.bytes enters deep h.coded.source h.coded.bytes)
    (by
      have capped : (word t.cap).toNat = t.cap := by rw [word, BitVec.toNat_ofNat]; omega
      change _ = _ ∧ _ ≤ (word t.cap).toNat ∧ (word t.cap).toNat < _ ∧ _
      rw [capped]
      exact ⟨rfl, by omega⟩)
    (tx.mono fun _ => lends) sized
    (RV64.Legacy.aligned_after (fun x seen => k0.frame.same x seen.2) env.tx given.lined)
    ⟨rfl, by change _ < Spend.TxRead.count u.mem (c.vm + 8 + 8); rw [count]; exact signs.2.2⟩
    ?_ other (k0.effect.cached (h.paused.stage.effect.cached cached)) (by omega)).mono
    fun v ⟨back, nil, hash, effect⟩ => ?_
  · have moved := given.hashes.now (fun x seen => lends (seen_reads k0.frame seen))
      fun x seen => k0.frame.same x seen.2
    change CachedHashes _ _ _ (Spend.TxRead.body u.mem (c.vm + 8))
    rwa [body, ← signs.1]
  obtain ⟨k1, h1⟩ := h.replied enters deep effect (of_decide_eq_true rfl) (by decide)
  refine ⟨⟨enters.back back, nil, hash.len, hash.room⟩,
    ⟨.owned (hash.new.owned k0.frame), ?_⟩, h1⟩
  have stored := hash.stored
  dsimp only at stored
  rw [body, ← signs.1, ← signs.2.1, given.amount] at stored
  exact stored

/-- From the parsed key to the signature hash. -/
theorem Walked.digest
    (h : Walked p H I sp depth c flags start first t cost
      (holdWords c t i j key sig (Legacy.kindOf method)) s.mem)
    (env : Env p I c cur index flags script start C)
    (needs : Needs p lib H depth fee hashFee checkFee I start C) (signs : Signs ctx c index start)
    (segwit : c.witness = true → (∃ d, 8 + (600 + d) ≤ depth ∧
      SegwitGiven p lib H d wireFee I ctx c.vm start) ∧ ¬WitnessScriptCode.KeyHash t.code)
    (parses : Spend.Parses t.code) (cached : writerAssert.Cached p H first)
    (run : Runs (here + 2963) sp c.thread s) (good : (s.regs 0).truncate 8 = (1 : BitVec 8))
    (room : cost + digestCost H hashFee wireFee c t.code.length start ≤ H.room first) :
    Served p lib (fun v => (Runs (here + 3217) sp c.thread v ∧ v.regs 3 = 32 ∧ v.regs 1 = 32) ∧
      Digested p H sp depth (v.regs 0) (Spend.ecdsaMessage ctx c.version t.code method).val v.mem ∧
      Walked p H I sp depth c flags start first t
        (cost + digestCost H hashFee wireFee c t.code.length start)
        (holdWords c t i j key sig (Legacy.kindOf method)) v.mem) s := by
  have user := needs.user
  have code := needs.code
  have f := h.paused.frame
  have load {off k : Nat} (part : off + k ≤ 296 ∨ 304 ≤ off ∧ off + k ≤ 376 ∨
      384 ≤ off ∧ off + k ≤ 440) := env.load user f part
  have program := load (off := 392) (k := 8) (by decide)
  have place := load (off := 72) (k := 8) (by decide)
  have mode := env.mode
  unfold Mode at mode
  unfold digestCost Call.version at *
  cases kind : c.witness with
  | false =>
    rw [kind] at mode room
    refine Served.block (askDigest h.paused.begin code user needs.deep run good
      ⟨program.1, program.2.trans mode⟩ ⟨place.1, place.2.trans env.index⟩)
      fun y ⟨enters, args⟩ => ?_
    have done := digested h env needs parses cached signs.2.2 enters args room
    rw [← signs.1, ← signs.2.1] at done
    exact done
  | true =>
    rw [kind] at mode room
    have ⟨⟨d, fits, given⟩, other⟩ := segwit kind
    have version := load (off := 384) (k := 8) (by decide)
    refine Served.block (askWitness h.paused.begin code user needs.deep run good
      ⟨program.1, program.2 ▸ mode.1⟩ ⟨version.1, version.2.trans mode.2⟩
      ⟨place.1, place.2.trans env.index⟩ (load (off := 96) (k := 8) (by decide)) given.present
      (load (off := 416) (k := 8) (by decide))) fun y ⟨enters, args⟩ => ?_
    refine (digestedWitness h env needs.deep signs ⟨d, fits, given⟩ other cached enters args
      room).bind fun z ⟨⟨run, nil, len, cap⟩, hash, walked⟩ => ?_
    refine Served.block (passWitness walked.paused.begin code run nil)
      fun w ⟨run, same, mem⟩ => .done ?_
    rw [mem, same 0 (by simp), same 1 (by simp), same 3 (by simp)]
    exact ⟨⟨run, len, cap⟩, hash, walked⟩

end BtcLean.Impl.ISA.X86.Multisig
