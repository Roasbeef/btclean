import RattleSignaturePrefix

/-!
  # Physical execution of the btcd signature header

  The receiver points to its four-byte verification flags. Rattle
  reads them from physical memory before selecting any test on the
  signature. The initial arithmetic flags are arbitrary.

  Checked claims:
  * The linked reader loads the receiver flags before testing the payload.
  * Every complete execution yields the checked endpoint. At least one
    completion exists for either dialect and any aligned physical bias.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte)
set_option maxRecDepth 131072
set_option maxHeartbeats 1000000

open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : RV64.Permissions} {m : Memory} {r : Nat → Word} {f : Flags} {fs : Word}

/-- The full register image after loading the verification flags. -/
def withFlags (m : Memory) (r : Nat → Word) : Nat → Word :=
  put r 2 (resize false (readLE m (r 0) 4))

/-- The cycle count includes the receiver read immediately before the
flag test. -/
def HeaderRead (n : Nat) (r : Nat → Word) (m : Memory) (fs : Word) (k : Nat) (t : State) : Prop :=
  ∃ j, k = j + 1 ∧ SignaturePrefix n (withFlags m r) m fs j t

private theorem zeroAdd (x : Word) : 0 + x = x := BitVec.zero_add x
private theorem addZero (x : Word) : x + 0 = x := BitVec.add_zero x

/-- Starting at the receiver read, the code needs just four readable
bytes there and the payload bytes selected by the verification flags
and the preceding header tests. -/
theorem signature_receiver {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (tag : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) 1)
    (length : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → m (r 3) = 0x30 →
      UserSpan p.readable (r 3 + 1) 1) :
    Segment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, f, m, fs⟩ (HeaderRead n r m fs) := by
  rattle_block mapped 25
  simp only [zeroAdd, addZero]
  refine ⟨receiver, aligned, ?_⟩
  refine (signature_prefix (r := withFlags m r) mapped ex size small tag length).mono ?_
  exact fun j _ hit => ⟨j, rfl, hit⟩

/-- With arbitrary initial processor flags, both dialects run the linked
header through the same cycles and RAM replies. The result exists and
agrees on the user bytes, PC, low registers and observed flags. -/
theorem btcd_signature_header {n : Nat}
    (mapped : Mapped btcdAMD64CheckSignatureEncodingBase btcdAMD64CheckSignatureEncoding m)
    (ex : UserSpan p.executable btcdAMD64CheckSignatureEncodingBase
      btcdAMD64CheckSignatureEncoding.size)
    (receiver : UserSpan p.readable (r 0) 4) (aligned : (r 0).toNat % 4 = 0)
    (size : r 1 = word n) (small : n < 2 ^ 63)
    (tag : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → UserSpan p.readable (r 3) 1)
    (length : checksHeader (withFlags m r 2) → 8 ≤ n → n ≤ 72 → m (r 3) = 0x30 →
      UserSpan p.readable (r 3 + 1) 1) :
    ConcreteSegment p ⟨btcdAMD64CheckSignatureEncodingBase + 23, r, .unknown, m, fs⟩
      (HeaderRead n r m fs) :=
  (signature_receiver mapped ex receiver aligned size small tag length).concrete rfl

#assert_axioms signature_receiver
#assert_axioms btcd_signature_header

end BtcLean.Impl.ISA.X86.Rattle
