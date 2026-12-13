import BtcLean.Impl.ISA.X86.EvalEmpty

/-!
  # The x86-64 VerifyScript frame

  Measure all offsets from the bottom of the space used by both the
  verifier and a nested interpreter call. The two interpreter calls
  reuse the same 1848-byte child frame.

  Checked claims:
  * The verifier saves its six callee registers and TLS canary above
    the temporary work area.
  * The live pointers, flags and error register match the incoming
    arguments at the start of the witness guard test.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead readLE_store32 readByte)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 65536

variable {p : Permissions} {r : Nat → Word} {f : Flags} {m : Memory}
  {base fs sp canary : Word}

private def entry := isa_region coreAMD64VerifyScript 0 873

/-- The prefix covers the prologue through the first verifier return. -/
def part := entry.val

/-- The executable prefix is a range of the loaded image. -/
theorem part_eq : part = region coreAMD64VerifyScript 0 873 :=
  entry.property

private theorem zeroAdd (a : Word) : 0 + a = a := BitVec.zero_add a

private theorem resume {addr : Word} {heap : Memory} {post : State → Prop}
    (mapped : Mapped base part m) (safe : DisjointRead sp 2632 base part.size)
    (frame : Framed m heap sp 2632)
    (run : Mapped base part heap →
      Framed m heap sp 2632 → CheckedArrives p ⟨addr, r, f, heap, fs⟩ post) :
    CheckedArrives p ⟨addr, r, f, heap, fs⟩ post :=
  run (frame.mapped safe mapped) frame

local macro "normalizeSp " stack:ident : tactic =>
  `(tactic|
    simp (config := { failIfUnchanged := false }) only
      [$stack:term, zeroAdd, BitVec.sub_eq_add_neg, BitVec.add_assoc,
        BitVec.reduceNeg, BitVec.reduceAdd])

local macro "save " image:ident safe:ident stack:ident write:ident : tactic =>
  `(tactic|
    (normalizeSp $stack
     refine ⟨Spend.xSlot $write (by decide), ?_⟩
     apply resume $image $safe
     · apply Framed.write
       · decide
       · assumption
     intro current kept
     x86_block current))

/-- Six callee-saved words and the guard immediately below them. -/
def Saved (m : Memory) (sp canary : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 2624#64) 8 = r 5 ∧ readLE m (sp + 2616#64) 8 = r 15 ∧
  readLE m (sp + 2608#64) 8 = r 14 ∧ readLE m (sp + 2600#64) 8 = r 13 ∧
  readLE m (sp + 2592#64) 8 = r 12 ∧ readLE m (sp + 2584#64) 8 = r 3 ∧
  readLE m (sp + 2568#64) 8 = canary

/-- The verifier saves the two scripts, checker and flags for both calls. -/
def Inputs (m : Memory) (sp : Word) (r : Nat → Word) : Prop :=
  readLE m (sp + 1944#64) 8 = r 7 ∧ readLE m (sp + 1928#64) 8 = r 6 ∧
  readLE m (sp + 1936#64) 8 = r 8 ∧
  (readLE m (sp + 1960#64) 4).truncate 32 = (r 1).truncate 32 ∧
  (readLE m (sp + 1960#64) 1).truncate 8 = (r 1).truncate 8

/-- The verifier retains the stack pointer, frame base and error pointer. -/
def Live (sp err : Word) (regs : Nat → Word) : Prop :=
  regs 4 = sp + 1872 ∧ regs 5 = sp + 2624 ∧ regs 15 = err

private theorem lowByte (m : Memory) (a v : Word) :
    (readLE (storeLE 4 m a v) a 1).truncate 8 = v.truncate 8 := by
  rw [readByte]
  simp [storeLE]

set_option maxHeartbeats 2000000 in
-- Check all six pushes, five argument stores and the canary spill.
/-- The linked verifier saves the caller and its own inputs before
testing the initialized witness guard. Only the reserved frame changes. -/
theorem start (mapped : Mapped base part m)
    (safe : DisjointRead sp 2632 base part.size) (write : UserSpan p.writable sp 2632)
    (stack : r 4 = sp + 2632)
    (tls : UserSpan p.readable (fs + 40) 8)
    (apart : DisjointRead sp 2632 (fs + 40) 8)
    (value : readLE m (fs + 40) 8 = canary)
    (ex : UserSpan p.executable base part.size) :
    CheckedArrives p ⟨base, r, f, m, fs⟩ (fun t =>
      t.pc = base + 74 ∧ Live sp (r 9) t.regs ∧ t.fsBase = fs ∧
      Framed m t.mem sp 2632 ∧ Saved t.mem sp canary r ∧ Inputs t.mem sp r ∧
      readLE t.mem (sp + 1952#64) 8 = r 2) := by
  have boundary : 74 < part.size := by decide +kernel
  have initial : Framed m m sp 2632 := fun _ _ _ => rfl
  rw [← BitVec.add_zero base]
  x86_block mapped
  iterate 11 save mapped safe stack write
  rename_i current filled
  normalizeSp stack
  refine ⟨tls, ?_⟩
  erw [filled _ _ apart, value]
  refine ⟨Spend.xSlot write (by decide), ?_⟩
  refine ⟨(ex.2 74 boundary).1, _, .refl, rfl, ?_, rfl, Framed.write (by decide) filled, ?_⟩
  · exact ⟨rfl, rfl, rfl⟩
  · dsimp only
    simp (disch := decide) only [Saved, Inputs, DisjointRead.read_field, Scan.read_eight,
      readLE_store32, lowByte, true_and]

end BtcLean.Impl.ISA.X86.Verify
