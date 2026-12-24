import BtcLean.Impl.ISA.RV64.SegwitStores

/-!
  # The object requests of the btcd BIP143 serializer on RV64

  The serializer asks the runtime for the zero hash and for a new object for
  the output index, for each constant byte of the P2WPKH script code and for
  the hash of a single output.

  Checked claims:
  * Every request names its type and its own return link.
  * Each constant byte lands in its new object.
-/

namespace BtcLean.Impl.ISA.RV64.Segwit

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- Control enters the trampoline of the allocator with the type `k`. -/
def Asks (k : GoType) (back sp g : Word) (m : Memory) (u : State) : Prop :=
  Enters btcdRV64NewObjectTrampolineBase back sp g m u ∧ u.regs 10 = k.base

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first m : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {r : Nat → Word}

/-- The zero hash. -/
theorem askZero (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 156, r, m⟩ (fun u =>
      Asks .hash (here + 168) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 2162408#64 = _)⟩

/-- The object for the output index. -/
theorem askVout (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 366, r, m⟩ (fun u =>
      Asks .four (here + 378) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1932904#64 = _)⟩

/-- The object for the length prefix. -/
theorem askPrefix (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 480, r, m⟩ (fun u =>
      Asks .one (here + 492) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for OP_DUP. -/
theorem askDup (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 516, r, m⟩ (fun u =>
      Asks .one (here + 528) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for OP_HASH160. -/
theorem askHash160 (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 554, r, m⟩ (fun u =>
      Asks .one (here + 566) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for the push of 20 bytes. -/
theorem askPush (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 592, r, m⟩ (fun u =>
      Asks .one (here + 604) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for OP_EQUALVERIFY. -/
theorem askEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 690, r, m⟩ (fun u =>
      Asks .one (here + 702) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for OP_CHECKSIG. -/
theorem askCheckSig (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 728, r, m⟩ (fun u =>
      Asks .one (here + 740) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 1938984#64 = _)⟩

/-- The object for the hash of one output. -/
theorem askSingle (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) :
    CheckedArrives p ⟨here + 962, r, m⟩ (fun u =>
      Asks .hash (here + 974) sp g m u) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  exact ⟨_, .refl, ⟨by dsimp only; decide, rfl, stack, thread, rfl⟩,
    (by decide : here + 2162408#64 = _)⟩

/-- The length prefix, 25. -/
theorem putPrefix (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 492, r, m⟩ (fun u =>
      u.pc = here + 498 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) 0x19) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- OP_DUP. -/
theorem putDup (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 528, r, m⟩ (fun u =>
      u.pc = here + 536 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) 0x76) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- OP_HASH160. -/
theorem putHash160 (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 566, r, m⟩ (fun u =>
      u.pc = here + 574 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) (-87)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- The push of 20 bytes. -/
theorem putPush (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 604, r, m⟩ (fun u =>
      u.pc = here + 610 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) 0x14) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- OP_EQUALVERIFY. -/
theorem putEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 702, r, m⟩ (fun u =>
      u.pc = here + 710 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) (-120)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

/-- OP_CHECKSIG. -/
theorem putCheckSig (h : Seat p H sp g tab d depth I start first l cost msg m)
    (code : Linked p I start (here, btcdRV64WitnessSignatureHashFunc))
    (stack : r 2 = sp) (thread : r 27 = g) (own : Span p.writable (r 10) 1) :
    CheckedArrives p ⟨here + 740, r, m⟩ (fun u =>
      u.pc = here + 748 ∧ u.regs 2 = sp ∧ u.regs 27 = g ∧ u.regs 10 = r 10 ∧
        u.mem = storeLE 1 m (r 10) (-84)) := by
  have text := code.now h.frame
  have ex := code.1
  dsimp only at text ex
  rv_window text ex
  refine putCode text ex (by simpa [word] using byteAt own 0 (by decide)) fun _ => ?_
  exact ⟨_, .refl, by dsimp only; decide, stack, thread, rfl, rfl⟩

end BtcLean.Impl.ISA.RV64.Segwit
