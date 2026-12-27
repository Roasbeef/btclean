import BtcLean.Impl.ISA.X86.Chain.WitnessProgram.Test

/-!
# The version that Core's witness program test returns on x86-64

Checked claims:

* `programRange`: the function stores the version and has the range of the bytes
  of the script.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (HeldScript Since changes_copy changes_frozen changes_parts
  taken_part)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs s : Word}
  {r u : Nat → Word} {bytes : List UInt8} {v : Nat} {m heap : Memory}

/-- The function has stored the version `v`. -/
structure ProgramRange (p : Permissions) (H : Heap (UserData p)) (fs : Word) (r : Nat → Word)
    (bytes : List UInt8) (s : Word) (m : Memory) (v : Nat) (u : Nat → Word) (heap : Memory) :
    Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 72#64
  /-- The vector for the program. -/
  u5 : u 5 = r 2
  /-- The bytes of the script. -/
  u3 : u 3 = s
  /-- Their end. -/
  u12 : u 12 = s + BitVec.ofNat 64 bytes.length
  /-- The direction flag. -/
  df : Forward u
  /-- A register that the function never touches. -/
  kept : Keeps [15] u r
  /-- The frame. -/
  frame : ProgramFrame p fs r m heap
  /-- So far only the version and the stack have changed. -/
  old : Changes [(r 6, 4), (r 4 - 4184#64, 4184)] m heap
  /-- The script. -/
  script : HeldScript (user p) H (r 7) bytes s heap
  /-- The version. -/
  value : readLE heap (r 6) 4 = BitVec.ofNat 64 v

set_option maxRecDepth 65536 in
/-- The function stores the version and finds the bytes of the script. -/
theorem programRange (site : ProgramSite p H r bytes s m) (few : v < 17)
    (size : 4 ≤ bytes.length ∧ bytes.length ≤ 42) {t : State}
    (now : ProgramFound p H fs r bytes s m v t) (host : Host p lib fs) :
    Leads p lib t (Reached (coreAMD64IsWitnessProgramBase + 229#64) fs
      (ProgramRange p H fs r bytes s m v)) := by
  obtain ⟨_, u, g, heap, _⟩ := t
  obtain ⟨rfl, tls, u4, u5, u6, u7, u0, df, kept, frame, old, script⟩ := now
  obtain rfl := tls.symm
  dsimp only at u4 u5 u6 u7 u0 df kept frame old script
  have ⟨link, _, stack, top, stackTaken, version, versionTaken, _, _, _, _, offVersion, _, _, _, _,
    versionScript, versionText, _⟩ := site
  have small := script.small
  have place : Shown (reads p) 8 (r 7, 32) := script.object
  have more : Part (r 4 - 4184#64, 4184) (r 4 - 4184#64, 4192) := .head (by decide)
  have mine := taken_part stackTaken more
  have code' := frame.code .isWitnessProgram
  have at_ := script.place
  replace old := fun _ : Unit => old
  have finish {q : Nat → Word} {g : Flags} {mid : Memory} (stores : Changes [(r 6, 4)] heap mid)
      (value : readLE mid (r 6) 4 = BitVec.ofNat 64 v) (q4 : q 4 = r 4 - 72#64) (q5 : q 5 = r 2)
      (q3 : q 3 = s) (q12 : q 12 = s + BitVec.ofNat 64 bytes.length) (df : Forward q)
      (others : Keeps [15] q r) :
      Leads p lib ⟨coreAMD64IsWitnessProgramBase + 229#64, q, g, mid, fs⟩ (Reached
        (coreAMD64IsWitnessProgramBase + 229#64) fs (ProgramRange p H fs r bytes s m v)) := by
    have taken : H.Owned heap (r 6) 4 := (Since.changes (H := H) (old ())
      (by simpa using mine)).owned versionTaken
    have part : Part (r 4 - 48#64, 56) (r 4 - 4184#64, 4192) := by region
    exact reached ⟨q4, q5, q3, q12, df, others,
      frame.copied host (changes_frozen (p := user p) stores (by simpa using version.write))
        (changes_copy stores (by simpa using (offVersion.symm.mono_right part))),
      (changes_parts (old ()) (by simp [Part.refl])).trans
        (changes_parts stores (by simp [Part.refl])),
      script.after (Since.changes stores (by simpa using taken)) (by simpa using versionScript)
        (by simpa using versionText), value⟩
  have stored : BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 v)) >>> 0)) = BitVec.ofNat 64 v := by
    rw [narrow_ofNat, wide_small (by omega), BitVec.ushiftRight_zero, narrow_ofNat,
      wide_small (by omega)]
  rcases at_ with ⟨size, le, rfl⟩ | ⟨size, start⟩
  · x_run code' 229
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun yes => absurd yes (by omega)) fun _ => ?_
    x_run code' 229
    rw [wide_small (by omega), BitVec.add_comm _ (r 7)]
    exact finish (by region) (by x_fact; exact stored) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps)
  · x_run code' 229
    rw [narrow_ofNat, toNat_small32 (by omega)]
    refine leads_branch (fun _ => ?_) fun no => absurd (by omega) no
    x_run code' 229
    rw [← narrow_ofNat, block_size (small.trans (by decide)), BitVec.add_comm _ s]
    exact finish (by region) (by x_fact; exact stored) (by x_fact) (by x_fact) (by x_fact)
      (by x_fact) (by x_fact) (by x_keeps)

end BtcLean.Impl.ISA.X86.Chain
