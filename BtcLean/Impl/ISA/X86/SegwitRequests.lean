import BtcLean.Impl.ISA.X86.SegwitCalls
import BtcLean.Impl.ISA.X86.SegwitPrologue

/-!
  # The object requests of the btcd BIP143 serializer on x86-64

  The serializer asks the runtime for the zero hash and for a new object for
  the output index, for each constant byte of the P2WPKH script code and for
  the hash of a single output.

  Checked claims:
  * Every request names its type and its own return address.
  * Each constant byte lands in its new object.
-/

namespace BtcLean.Impl.ISA.X86.Segwit

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

/-- Control enters the allocator with the type `k`. -/
def Asks (k : GoType) (back sp g : Word) (m : Memory) (u : State) : Prop :=
  Enters btcdAMD64NewObjectBase back sp g m u ∧ u.regs 0 = k.base

variable {p : Permissions} {H : GoHeap} {sp g tab d : Word} {depth : Nat} {I : Word → Prop}
  {start first : Memory} {l : Fields} {cost : Nat} {msg : List UInt8} {s : State}

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x

private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- The zero hash. -/
theorem askZero (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 179) sp g s) :
    CheckedArrives p s (Asks .hash (here + 191) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (179 + (7 + 2561990)) = _)⟩

/-- The object for the output index. -/
theorem askVout (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 470) sp g s) :
    CheckedArrives p s (Asks .four (here + 485) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (470 + (7 + 2331843)) = _)⟩

/-- The object for the length prefix. -/
theorem askPrefix (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 585) sp g s) :
    CheckedArrives p s (Asks .one (here + 597) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (585 + (7 + 2337808)) = _)⟩

/-- The object for OP_DUP. -/
theorem askDup (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 636) sp g s) :
    CheckedArrives p s (Asks .one (here + 648) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (636 + (7 + 2337757)) = _)⟩

/-- The object for OP_HASH160. -/
theorem askHash160 (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 687) sp g s) :
    CheckedArrives p s (Asks .one (here + 699) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (687 + (7 + 2337706)) = _)⟩

/-- The object for the push of 20 bytes. -/
theorem askPush (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 738) sp g s) :
    CheckedArrives p s (Asks .one (here + 750) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (738 + (7 + 2337655)) = _)⟩

/-- The object for OP_EQUALVERIFY. -/
theorem askEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 880) sp g s) :
    CheckedArrives p s (Asks .one (here + 892) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (880 + (7 + 2337513)) = _)⟩

/-- The object for OP_CHECKSIG. -/
theorem askCheckSig (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 930) sp g s) :
    CheckedArrives p s (Asks .one (here + 942) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (930 + (7 + 2337463)) = _)⟩

/-- The object for the hash of one output. -/
theorem askSingle (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc)) (user : Canonical p)
    (deep : 8 ≤ depth) (at_ : Runs (here + 1169) sp g s) :
    CheckedArrives p s (Asks .hash (here + 1181) sp g s.mem) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text
  simp only [at_.stack]
  exact ⟨below user h.frame deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, at_.thread, at_.low, at_.high⟩,
      congrArg (storeLE _ _ _) (by decide)⟩, (by decide : here + (1169 + (7 + 2561000)) = _)⟩

/-- The length prefix, 25. -/
theorem putPrefix (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 597) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 600) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0x19) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 600
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- OP_DUP. -/
theorem putDup (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 648) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 651) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0x76) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 651
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- OP_HASH160. -/
theorem putHash160 (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 699) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 702) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0xa9) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 702
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The push of 20 bytes. -/
theorem putPush (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 750) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 753) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0x14) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 753
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- OP_EQUALVERIFY. -/
theorem putEqualVerify (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 892) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 895) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0x88) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 895
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- OP_CHECKSIG. -/
theorem putCheckSig (h : Seat p H sp g tab d depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WitnessSignatureHashFunc))
    (at_ : Runs (here + 942) sp g s) (own : UserSpan p.writable (s.regs 0) 1) :
    CheckedArrives p s (fun u => Runs (here + 945) sp g u ∧ u.regs 0 = s.regs 0 ∧
      u.mem = storeLE 1 s.mem (s.regs 0) 0xac) := by
  refine block h code at_ fun f fs text ex => ?_
  x86_block text 945
  simp only [zeroAdd, addZero]
  exact ⟨own, by dsimp only; decide, _, .refl,
    at_.next (by dsimp only; decide) ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

end BtcLean.Impl.ISA.X86.Segwit
