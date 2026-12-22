import RattleMemoryAddress

/-!
  # Common effective addresses and data transfers

  Rattle forms a memory operand from a segment, an optional pair of
  registers, a scale and a displacement. The finality helpers use a
  base, with an optional scaled index. In that fragment the two
  interpreters compute the same address from the same low registers.

  Checked claims:
  * Translation uses the address computed by btclean.
  * Register writes after a load use exactly the requested width.
  * A store from a 64-bit register emits its eight bytes in order.
-/

open X86 X86.Insn
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

/-- A 64-bit address with a base register and optional scaled index. -/
def memAddress (seg : Seg) (base : Gpr) (index : Option Index) (d : Word) : Address :=
  ⟨seg, .regs (some base) index, d, .b64⟩

/-- The corresponding flat-address operand for btclean. -/
def memOperand (base : Gpr) (index : Option Index) (d : Word) : Operand :=
  .mem false (some base.number) (index.map (·.reg.number))
    ((index.map (·.scale.shift)).getD 0) d

/-- The linear address at which btclean accesses the operand. -/
def memOffset (s : State) (base : Gpr) (index : Option Index) (d : Word) : Word :=
  addressOf s false (some base.number) (index.map (·.reg.number))
    ((index.map (·.scale.shift)).getD 0) d

/-- Both address registers, when present, name shared GPRs. -/
def LowAddress (base : Gpr) (index : Option Index) : Prop :=
  base.number < 16 ∧ ∀ i ∈ index, i.reg.number < 16

variable {s : State} {r : Regs} {seg : Seg} {b : Gpr} {ix : Option Index}
  {d : Word} {n : Nat} {permit : Word → Prop}

/-- Rattle's effective address is btclean's offset, including the scale
and displacement. Neither computation writes any register. -/
theorem effective_eq (e : Sem.Env) (seg : Seg) (d : Word) (same : SameGprs s r)
    (low : LowAddress b ix) :
    effectiveAddress (memAddress seg b ix d) e r = .ret (memOffset s b ix d, r) := by
  change Prog.ret ((r.gpr.get b + (ix.map fun i => r.gpr.get i.reg <<< i.scale.shift).getD 0)
    + d, r) = _
  rw [same b low.1]
  cases ix with
  | none => simp [memOffset, addressOf]
  | some i =>
    simp only [Option.map_some, Option.getD_some, same i.reg (low.2 i rfl)]
    simp [memOffset, addressOf]

/-- Each permitted aligned memory operand requests the translation of
its common effective address. -/
theorem translated_operand (e : Sem.Env) (kind : AccessKind)
    (same : SameGprs s r) (low : LowAddress b ix)
    (flat : Flat r) (ds : seg = .ds ∨ seg = .ss) (width : n = 4 ∨ n = 8)
    (span : UserSpan permit (memOffset s b ix d) n)
    (aligned : (memOffset s b ix d).toNat % n = 0) :
    Translates (locateMem (memAddress seg b ix d) n kind e r)
      kind (memOffset s b ix d) n (fun p => .ret (List.range' p n, r)) := by
  unfold locateMem
  rw [bind_ret _ (effective_eq e seg d same low)]
  exact locate_aligned e flat ds width span aligned kind

/-- A permitted aligned read supplies the low bits of btclean's memory
word and preserves every register. -/
theorem read_operand (e : Sem.Env) (sz : Size)
    (same : SameGprs s r) (low : LowAddress b ix)
    (flat : Flat r) (ds : seg = .ds ∨ seg = .ss) (width : sz = .b32 ∨ sz = .b64)
    (span : UserSpan permit (memOffset s b ix d) sz.bytes)
    (aligned : (memOffset s b ix d).toNat % sz.bytes = 0) :
    ReadsAt (readMem sz (memAddress seg b ix d) e r) s.mem (memOffset s b ix d) sz.bytes
      (.ret (Bits.zext sz.bits (readLE s.mem (memOffset s b ix d) sz.bytes), r)) := by
  have bytes : sz.bytes = 4 ∨ sz.bytes = 8 := by rcases width with rfl | rfl <;> decide
  have bits : sz.bits = 8 * sz.bytes := by rcases width with rfl | rfl <;> decide
  exact (translated_operand e .read same low flat ds bytes span aligned).load e s.mem _ bytes bits

/-- Rattle reads a 32- or 64-bit user operand into a low general register. -/
def loadOp (wide : Bool) (dst : Gpr) (a : Address) : Instr :=
  if wide then .move (.mov .b64 (.reg (.low dst) (.mem a)))
  else .move (.mov .b32 (.reg (.low dst) (.mem a)))

/-- Rattle writes a 64-bit register to a user address. -/
def storeOp (src : Gpr) (a : Address) : Instr :=
  .move (.mov .b64 (.mem a (.reg (.low src))))

/-- The access size of a 32- or 64-bit operand, in bytes. -/
abbrev dataBytes (wide : Bool) : Nat := if wide then 8 else 4

/-- Rattle's full load dispatch reads the byte memory and updates
the target GPR. A 32-bit result clears the upper half. -/
theorem dispatch_load (e : Sem.Env) (wide : Bool) (dst : Gpr)
    (same : SameGprs s r) (low : LowAddress b ix)
    (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (span : UserSpan permit (memOffset s b ix d) (dataBytes wide))
    (aligned : (memOffset s b ix d).toNat % dataBytes wide = 0) :
    let a := memOffset s b ix d
    let v := resize wide (readLE s.mem a (dataBytes wide))
    ReadsAt ((loadOp wide dst (memAddress seg b ix d)).dispatch e r) s.mem a (dataBytes wide)
      (.ret ((), { r with gpr := r.gpr.set dst v })) := by
  cases wide
  · exact (read_operand e .b32 same low flat ds (.inl rfl) span aligned).bind
      (fun x => writeGpr .b32 dst x.1 e x.2)
  · exact (read_operand e .b64 same low flat ds (.inr rfl) span aligned).bind
      (fun x => writeGpr .b64 dst x.1 e x.2)

/-- Rattle's full 64-bit store dispatch issues btclean's register value
at the common user address and leaves all registers unchanged. -/
theorem dispatch_store (e : Sem.Env) (src : Gpr) (ls : src.number < 16)
    (same : SameGprs s r) (low : LowAddress b ix)
    (flat : Flat r) (ds : seg = .ds ∨ seg = .ss)
    (span : UserSpan permit (memOffset s b ix d) 8)
    (aligned : (memOffset s b ix d).toNat % 8 = 0) :
    WritesAt ((storeOp src (memAddress seg b ix d)).dispatch e r) (memOffset s b ix d) 8
      (s.regs src.number) (.ret ((), r)) := by
  rw [← same src ls]
  exact (translated_operand e .write same low flat ds (.inr rfl) span aligned).store e _ (.inr rfl)

#assert_axioms dispatch_load
#assert_axioms dispatch_store

end BtcLean.Impl.ISA.X86.Rattle
