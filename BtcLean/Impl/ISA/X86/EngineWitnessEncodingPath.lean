import BtcLean.Impl.ISA.X86.EngineWitnessEncodingChecks

/-!
  # The x86-64 legacy route to ECDSA key parsing

  Checked claims:
  * Clearing just the tested bits suffices for both nil returns.
  * The same input key reaches both the encoding check and the
    public-key parser after the two linked nil returns.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8}

/-- Both checks return nil. The final call selects the actual key slice. -/
structure EncodingPath (out t result : State) (method : UInt8) : Prop where
  /-- The two returns pass through the selected receiver and original key. -/
  path : ∃ u w y, EncodingReturned permissions valueFrame t u ∧
    u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ CheckedTrace permissions u w ∧
    w.pc = btcdAMD64CheckPubKeyEncodingBase ∧ w.regs 0 = out.regs 9 ∧
    w.regs 3 = out.regs 0 ∧ w.regs 1 = out.regs 3 ∧ w.regs 7 = out.regs 1 ∧
    EncodingReturned permissions valueFrame w y ∧
    y.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 306 ∧ CheckedTrace permissions y result
  /-- The linked primitive begins here. -/
  pc : result.pc = btcdAMD64ECDSAPubKeyParsesBase
  /-- The newly pushed link points to the parser's next test. -/
  link : readLE result.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 331
  /-- RSP points to that link. -/
  stack : result.regs 4 = valueFrame + 48
  /-- The hash method, caller arguments and stack guard survive. -/
  held : EncodingState out result method
  /-- The key slice contains the same three words as at the parser's entry. -/
  args : result.regs 0 = out.regs 0 ∧ result.regs 3 = out.regs 3 ∧ result.regs 1 = out.regs 1

/-- The actual nil return from the signature checker leads through the
second checker into the key primitive on the same checked trace. -/
theorem EncodingEntry.parseKeyAfter {bits : Word}
    (first : EncodingReturned permissions valueFrame t u)
    (back : u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269)
    (path : CheckedTrace permissions u w)
    (pc : w.pc = btcdAMD64CheckPubKeyEncodingBase) (top : w.regs 4 = valueFrame + 48)
    (vm : w.regs 0 = out.regs 9) (ptr : w.regs 3 = out.regs 0)
    (len : w.regs 1 = out.regs 3) (cap : w.regs 7 = out.regs 1)
    (link : readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 306)
    (ready : EncodingState out w method)
    (receiver : out.regs 9 = window 0)
    (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000)
    (flags : readLE out.mem (out.regs 9 + 0) 4 = bits)
    (base : Loaded live old out.mem btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey
      (UserSpan permissions.executable btcdAMD64ParseBaseSigAndPubkeyBase
        btcdAMD64ParseBaseSigAndPubkey.size))
    (keySkip : EncodingSkip 252 ((bits.truncate 32).zeroExtend 64))
    (keyCode : Loaded live old out.mem btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding
      (UserSpan permissions.executable btcdAMD64CheckPubKeyEncodingBase
        btcdAMD64CheckPubKeyEncoding.size)) :
    ∃ result, EncodingPath out t result method ∧ CheckedTrace permissions u result := by
  have check := keyCode.after ready.kept
  obtain ⟨y, ret, addr, rsp, nil, held⟩ := ready.checkWith (off := 252) receiver guard flags
    keySkip (.inr ⟨rfl, rfl, rfl⟩) check pc top vm link (by decide)
  have code := base.after held.kept
  obtain ⟨_, result, call, target, stack, bp, g, fs, lo, hi, a, b, c, mem⟩ :=
    invokeKeyParsing code.1 code.2.1 (readable (by decide))
      (writable (by decide) (by decide)) addr rsp nil
  obtain ⟨_, _, _, _, x, n, z, _⟩ := held.saved
  refine ⟨result, ?_, ?_⟩
  · refine ⟨⟨u, w, y, first, back, path, pc, vm, ptr, len, cap, ret, addr, call⟩,
      target, ?_, stack, held.after bp g fs lo hi ?_, a.trans x, b.trans n, c.trans z⟩
    · rw [mem, Scan.read_eight]
    rw [mem]
    apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  obtain ⟨pre, _, trace, _, step, rfl⟩ := ret.1
  exact (path.trans (trace.tail step)).trans call

/-- The selected byte parser follows both checked returns into ECDSAPubKeyParses. -/
theorem EncodingEntry.parseKeyWith {bits : Word}
    (state : EncodingState out t method)
    (call : EncodingCall permissions valueFrame out t)
    (link : readLE t.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 269)
    (receiver : out.regs 9 = window 0)
    (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000)
    (flags : readLE out.mem (out.regs 9 + 0) 4 = bits)
    (sigSkip : EncodingSkip 1313 ((bits.truncate 32).zeroExtend 64))
    (loaded : Loaded live old t.mem btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding
      (UserSpan permissions.executable btcdAMD64CheckSignatureEncodingBase
        btcdAMD64CheckSignatureEncoding.size))
    (base : Loaded live old out.mem btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey
      (UserSpan permissions.executable btcdAMD64ParseBaseSigAndPubkeyBase
        btcdAMD64ParseBaseSigAndPubkey.size))
    (keySkip : EncodingSkip 252 ((bits.truncate 32).zeroExtend 64))
    (keyCode : Loaded live old out.mem btcdAMD64CheckPubKeyEncodingBase
      btcdAMD64CheckPubKeyEncoding
      (UserSpan permissions.executable btcdAMD64CheckPubKeyEncodingBase
        btcdAMD64CheckPubKeyEncoding.size)) :
    ∃ result, EncodingPath out t result method := by
  obtain ⟨u, w, first, back, path, pc, top, vm, ptr, len, cap, link, ready⟩ :=
    EncodingEntry.keyCallWith state call link receiver guard flags sigSkip loaded base
  obtain ⟨result, final, _⟩ := EncodingEntry.parseKeyAfter first back path pc top vm ptr len cap
    link ready receiver guard flags base keySkip keyCode
  exact ⟨result, final⟩

/-- The original zero word takes the same checked path into the public-key parser. -/
theorem EncodingEntry.parseKey
    (entry : EncodingEntry m body i sig h signature key s v out t method) :
    ∃ result, EncodingPath out t result method :=
  EncodingEntry.parseKeyWith entry.state entry.call entry.link entry.parser.engine
    entry.parser.guard entry.parser.flags ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    entry.loaded (entry.parser.code 3 rfl)
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    (entry.parser.context.call.loaded.encoding.after entry.parser.path.kept)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
