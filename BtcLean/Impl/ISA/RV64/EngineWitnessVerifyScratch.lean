import BtcLean.Impl.ISA.RV64.EngineWitnessEqualDecision

/-!
  # Caller memory at the two RV64 runtime services

  The mismatch path calls concatstring2 and convT with the same
  caller SP. Both services have a pair of caller spill words. Their
  private stack bytes below SP may vary independently.

  Checked claims:
  * The saved caller link survives both effects.
  * Each service publishes its two actual argument words.
-/
namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

variable {a b c q z : State} {x : Word}


variable {y : State}

variable {stringScratch boxScratch : Memory}


variable {off off' first second : Word} {scratch : Memory}

/-- The private stack extends up to the verification helper's SP. -/
def verifyScratch : Nat := checkSP.toNat - 0x7000

/-- The returned service state includes the two argument spills
and arbitrary bytes in the private stack. -/
def serviceReturn (scratch : Memory) (z : State) (off off' first second : Word) : State :=
  let args := storeLE 8 (storeLE 8 z.mem (checkSP + off) first) (checkSP + off') second
  {z with mem := fun x => if (x - 0x7000).toNat < verifyScratch then scratch x else args x}

/-- The spill area does not include the saved link or the
later local error fields. -/
def serviceSlots : Word := checkSP + 8

/-- Each service can write its two spill words and the separate
lower scratch, retaining the returned register state. -/
structure SpillReply (scratch : Memory) (z b : State) (off off' first second : Word) : Prop where
  /-- The service's own return is extended with the two caller spills. -/
  reply : b = serviceReturn scratch z off off' first second
  /-- The private stack is writable. -/
  write : Span permissions.writable 0x7000 verifyScratch
  /-- The caller's spill region is writable. -/
  slots : Span permissions.writable serviceSlots 32
  /-- The first argument appears in its assigned word. -/
  left : readLE b.mem (checkSP + off) 8 = first
  /-- The second argument appears in its assigned word. -/
  right : readLE b.mem (checkSP + off') 8 = second
  /-- Arbitrary scratch effects end below the saved link. -/
  lower : Framed (storeLE 8 (storeLE 8 z.mem (checkSP + off) first) (checkSP + off') second)
    b.mem 0x7000 verifyScratch
  /-- Both argument writes are confined to the caller's slots. -/
  frame : Framed z.mem (storeLE 8 (storeLE 8 z.mem (checkSP + off) first) (checkSP + off') second)
    serviceSlots 32
  /-- The final PC is the service's continuation. -/
  pc : b.pc = z.pc
  /-- The service's register results are unchanged. -/
  regs : b.regs = z.regs

/-- Each pair of disjoint spill slots outside scratch supports
a deterministic response for every choice of the lower bytes. -/
theorem serviceReturn_spills (scratch : Memory) (z : State) (off off' first second : Word)
    (a : DisjointRead 0x7000 verifyScratch (checkSP + off) 8)
    (b : DisjointRead 0x7000 verifyScratch (checkSP + off') 8)
    (gap : DisjointRead (checkSP + off') 8 (checkSP + off) 8)
    (lo : (checkSP + off - serviceSlots).toNat + 8 ≤ 32)
    (hi : (checkSP + off' - serviceSlots).toNat + 8 ≤ 32) :
    SpillReply scratch z (serviceReturn scratch z off off' first second) off off' first second := by
  have frame : Framed (storeLE 8 (storeLE 8 z.mem (checkSP + off) first)
      (checkSP + off') second) (serviceReturn scratch z off off' first second).mem
      0x7000 verifyScratch := by
    intro x n away
    induction n with
    | zero => simp only [readLE]
    | succ n ih =>
      rw [readLE, readLE, ih (fun j hj => away j (by omega))]
      simp only [serviceReturn, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]
  refine ⟨rfl, writable (by decide) (by decide), writable (by decide) (by decide),
    ?_, ?_, frame, ?_, by simp only [serviceReturn], by simp only [serviceReturn]⟩
  · rw [frame _ _ a, gap.read_store, Scan.read_eight]
  · rw [frame _ _ b, Scan.read_eight]
  intro x n clear
  have apart {slot : Word} (fit : (slot - serviceSlots).toNat + 8 ≤ 32) :
      DisjointRead slot 8 x n := by
    simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm serviceSlots,
      BitVec.sub_add_cancel] using clear.storeField (slot - serviceSlots).toNat 8 fit
  rw [(apart hi).read_store, (apart lo).read_store]

/-- Memory reads outside scratch and the caller spill area
are exactly those of the underlying service result. -/
theorem SpillReply.read (h : SpillReply scratch z b off off' first second)
    (lower : DisjointRead 0x7000 verifyScratch x n)
    (slots : DisjointRead serviceSlots 32 x n) : readLE b.mem x n = readLE z.mem x n :=
  (h.lower _ _ lower).trans (h.frame _ _ slots)

/-- The message bytes outside the scratch and caller spill area
are preserved by either runtime response. -/
theorem SpillReply.bytes (h : SpillReply scratch z b off off' first second)
    (lower : DisjointRead 0x7000 verifyScratch x n)
    (slots : DisjointRead serviceSlots 32 x n) : stringBytes b.mem x n = stringBytes z.mem x n :=
  (stringBytes_framed h.lower lower).trans (stringBytes_framed h.frame slots)

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
