import BtcLean.Impl.ISA.RV64.ExecutePolicyStart

/-!
  # The RV64 signature and public-key encoding masks

  Checked claims:
  * Both distinct mask sequences lead to their respective nil returns
    when their respective policy bits are clear.
  * Each epilogue restores the saved link and original stack pointer.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

/-- The return site receives a nil error, the caller's original stack
pointer and thread, and exactly the memory left by the prologue. -/
def PolicyBack (m : Memory) (sp ra g : Word) (t : State) : Prop :=
  t.pc = ra ∧ t.regs 2 = sp + 48 ∧ t.regs 27 = g ∧ t.mem = m ∧
  t.regs 10 = 0 ∧ t.regs 11 = 0

/-- Only the masks used by the selected method need to be clear.
The signature mask includes DERSIG and the key mask does not. -/
def PolicySkip (base bits : Word) : Prop :=
  bits &&& 2048 = 0 ∧
    (base = btcdRV64CheckSignatureEncodingBase → bits &&& 64 = 0 ∧ bits &&& 128 = 0) ∧
    (base = btcdRV64CheckPubKeyEncodingBase → bits &&& 32768 = 0)

/-- Clearing bits 6, 7 and 11 skips the three signature encoding checks
and returns through the actual link saved on the stack. -/
theorem signatureMasksWith {bits : Word}
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding.size)
    (flags : r 5 = bits)
    (skip : PolicySkip btcdRV64CheckSignatureEncodingBase bits) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckSignatureEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) := by
  unfold PolicyBack
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckSignatureEncodingBase
        btcdRV64CheckSignatureEncoding.size) := Need.some.mpr ex
  have inactive := skip.2.1 rfl
  rv_block mapped
  rw [flags, ite_eq_right (by rw [inactive.1]; decide)]
  rv_block mapped
  rw [flags, ite_eq_right (by rw [inactive.2]; decide)]
  rv_block mapped
  rw [flags, ite_eq_left (by rw [beq_iff_eq]; exact skip.1)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The original zero word also skips the signature checks and returns nil. -/
theorem signatureMasks
    (mapped : Mapped btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding m)
    (ex : TextAccess p btcdRV64CheckSignatureEncodingBase btcdRV64CheckSignatureEncoding.size)
    (flags : r 5 = 0) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckSignatureEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) :=
  signatureMasksWith mapped ex flags ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    top saved even link

/-- The witness-key and strict-encoding flag tests both skip their
checks and return nil through the saved link if bits 15 and 11 are clear. -/
theorem keyMasksWith {bits : Word}
    (mapped : Mapped btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding m)
    (ex : TextAccess p btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding.size)
    (flags : r 5 = bits)
    (skip : PolicySkip btcdRV64CheckPubKeyEncodingBase bits) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckPubKeyEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) := by
  unfold PolicyBack
  have access : Need (some p)
      (fun p => TextAccess p btcdRV64CheckPubKeyEncodingBase
        btcdRV64CheckPubKeyEncoding.size) := Need.some.mpr ex
  have inactive := skip.2.2 rfl
  rv_block mapped
  rw [flags, ite_eq_left (by rw [beq_iff_eq]; exact inactive)]
  rv_block mapped
  rw [flags, ite_eq_left (by rw [beq_iff_eq]; exact skip.1)]
  rv_block mapped
  rw [top, saved]
  exact ⟨link, even, rfl, trivial⟩

/-- The original zero word also skips the key checks and returns nil. -/
theorem keyMasks
    (mapped : Mapped btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding m)
    (ex : TextAccess p btcdRV64CheckPubKeyEncodingBase btcdRV64CheckPubKeyEncoding.size)
    (flags : r 5 = 0) (top : r 2 = sp)
    (saved : readLE m sp 8 = ra) (even : ra &&& ~~~1 = ra)
    (link : DataAccess p.readable sp 8) :
    RunToRet (some p) ⟨btcdRV64CheckPubKeyEncodingBase + 46, r, m⟩
      (PolicyBack m sp ra (r 27)) :=
  keyMasksWith mapped ex flags ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    top saved even link

end BtcLean.Impl.ISA.RV64.Execute
