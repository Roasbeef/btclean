import BtcLean.Impl.ISA.X86.EngineWitnessEncodingState

/-!
  # The x86-64 nil returns before ECDSA parsing

  Checked claims:
  * Clearing just the selected masks suffices for each nil return.
  * Both empty error interfaces follow from the linked flag checks.
  * The intermediate call reloads the same engine and key slice.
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

variable {method : UInt8} {site link : Word} {code : Array (BitVec 8)} {off : Nat}

/-- The linked checker returns through the actual call link on the
original stack guard when the selected masks are clear. -/
theorem EncodingState.checkWith {bits : Word}
    (held : EncodingState out t method)
    (receiver : out.regs 9 = window 0)
    (guard : readLE out.mem (0x6000 + 16) 8 = 0x7000)
    (flags : readLE out.mem (out.regs 9 + 0) 4 = bits)
    (skip : EncodingSkip off ((bits.truncate 32).zeroExtend 64))
    (which : EncodingSite site code off)
    (loaded : Loaded live old t.mem site code (UserSpan permissions.executable site code.size))
    (pc : t.pc = site) (stack : t.regs 4 = valueFrame + 48)
    (vm : t.regs 0 = out.regs 9)
    (address : readLE t.mem (valueFrame + 48) 8 = link)
    (user : link.toNat < 2 ^ 47) :
    ∃ u, EncodingReturned permissions valueFrame t u ∧ u.pc = link ∧
      u.regs 4 = valueFrame + 56 ∧ u.regs 0 = 0 ∧ EncodingState out u method := by
  have engine := vm.trans receiver
  have sep : DisjointRead valueFrame 200 (t.regs 0) 4 := by
    rw [engine]
    exact separate (by decide) (by decide) (by decide)
  obtain ⟨u, ret⟩ := which.checkedWith (bits := bits) loaded.1 loaded.2.1
    (readable (by decide))
    (writable (by decide) (by decide)) (by rw [held.g]; exact readable (by decide))
    (by rw [held.g, held.frame _ _ (separate (by decide) (by decide) (by decide)), guard]
        decide)
    pc stack (by rw [engine]; exact readable (by decide))
    (by rw [held.frame _ _ sep, vm]; simpa using flags) skip
    (by rw [engine]; exact separate (by decide) (by decide) (by decide))
    (by rw [address]; exact user)
  obtain ⟨_, dest, top, bp, th, tls, lo, hi, nil, _⟩ := id ret
  exact ⟨u, ret, dest.trans address, top, nil, held.after bp th tls lo hi ret.frame⟩

/-- When all flags are zero, the same helper preserves the original parser state. -/
theorem EncodingState.check (held : EncodingState out t method)
    (entry : ParserEntry m body i sig h signature key s v out)
    (which : EncodingSite site code off)
    (loaded : Loaded live old t.mem site code (UserSpan permissions.executable site code.size))
    (pc : t.pc = site) (stack : t.regs 4 = valueFrame + 48)
    (vm : t.regs 0 = out.regs 9)
    (address : readLE t.mem (valueFrame + 48) 8 = link)
    (user : link.toNat < 2 ^ 47) :
    ∃ u, EncodingReturned permissions valueFrame t u ∧ u.pc = link ∧
      u.regs 4 = valueFrame + 56 ∧ u.regs 0 = 0 ∧ EncodingState out u method :=
  held.checkWith entry.engine entry.guard entry.flags
    ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩ which loaded pc stack vm address user

/-- The caller reloads the selected key and calls its checker after
a nil signature result, with the actual saved method intact. -/
theorem EncodingEntry.keyCallAfter
    (addr : u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269)
    (rsp : u.regs 4 = valueFrame + 56) (nil : u.regs 0 = 0)
    (held : EncodingState out u method)
    (base : Loaded live old out.mem btcdAMD64ParseBaseSigAndPubkeyBase
      btcdAMD64ParseBaseSigAndPubkey
      (UserSpan permissions.executable btcdAMD64ParseBaseSigAndPubkeyBase
        btcdAMD64ParseBaseSigAndPubkey.size)) :
    ∃ w, CheckedTrace permissions u w ∧
      w.pc = btcdAMD64CheckPubKeyEncodingBase ∧ w.regs 4 = valueFrame + 48 ∧
      w.regs 0 = out.regs 9 ∧ w.regs 3 = out.regs 0 ∧ w.regs 1 = out.regs 3 ∧
      w.regs 7 = out.regs 1 ∧
      readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 306 ∧
      EncodingState out w method := by
  have code := base.after held.kept
  obtain ⟨_, w, path, target, stack, bp, g, fs, lo, hi, vm, ptr, len, cap, mem⟩ :=
    invokeKeyEncoding code.1 code.2.1 (readable (by decide))
      (writable (by decide) (by decide)) addr rsp nil
  obtain ⟨_, _, _, _, x, y, z, _, _, e⟩ := held.saved
  refine ⟨w, path, target, stack, vm.trans e, ptr.trans x,
    len.trans y, cap.trans z, ?_, held.after bp g fs lo hi ?_⟩
  · rw [mem, Scan.read_eight]
  rw [mem]
  apply Framed.write (by decide)
  exact fun _ _ _ => rfl

/-- The signature check returns nil and the next call enters the key
encoding check, with the receiver and three input words reloaded. -/
theorem EncodingEntry.keyCallWith {bits : Word}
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
        btcdAMD64ParseBaseSigAndPubkey.size)) :
    ∃ u w, EncodingReturned permissions valueFrame t u ∧
      u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ CheckedTrace permissions u w ∧
      w.pc = btcdAMD64CheckPubKeyEncodingBase ∧ w.regs 4 = valueFrame + 48 ∧
      w.regs 0 = out.regs 9 ∧ w.regs 3 = out.regs 0 ∧ w.regs 1 = out.regs 3 ∧
      w.regs 7 = out.regs 1 ∧
      readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 306 ∧
      EncodingState out w method := by
  obtain ⟨_, pc, top, _, _, _, _, _, engine, _⟩ := call
  obtain ⟨u, ret, addr, rsp, nil, held⟩ := state.checkWith (off := 1313) receiver guard flags
    sigSkip (.inl ⟨rfl, rfl, rfl⟩) loaded pc top engine link (by decide)
  obtain ⟨w, path, next⟩ := EncodingEntry.keyCallAfter addr rsp nil held base
  exact ⟨u, w, ret, addr, path, next⟩

/-- The clear-flags caller also reaches the key encoding check. -/
theorem EncodingEntry.keyCall
    (entry : EncodingEntry m body i sig h signature key s v out t method) :
    ∃ u w, EncodingReturned permissions valueFrame t u ∧
      u.pc = btcdAMD64ParseBaseSigAndPubkeyBase + 269 ∧ CheckedTrace permissions u w ∧
      w.pc = btcdAMD64CheckPubKeyEncodingBase ∧ w.regs 4 = valueFrame + 48 ∧
      w.regs 0 = out.regs 9 ∧ w.regs 3 = out.regs 0 ∧ w.regs 1 = out.regs 3 ∧
      w.regs 7 = out.regs 1 ∧
      readLE w.mem (valueFrame + 48) 8 = btcdAMD64ParseBaseSigAndPubkeyBase + 306 ∧
      EncodingState out w method :=
  EncodingEntry.keyCallWith entry.state entry.call entry.link entry.parser.engine
    entry.parser.guard entry.parser.flags ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    entry.loaded (entry.parser.code 3 rfl)

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
