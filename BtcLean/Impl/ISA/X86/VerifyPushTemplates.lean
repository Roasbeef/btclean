import BtcLean.Impl.ISA.Spend.Payload
import BtcLean.Impl.ISA.Spend.PushSequence
import BtcLean.Impl.ISA.X86.VerifyPushTest

/-!
  # Template checks on x86-64 data pushes

  Both linked calls read the original script object after the
  interpreter returns. A nonempty push has an opcode between 1
  and 78, excluding both P2SH and encoded witness versions.

  Checked claims:
  * The preserved script supplies the bytes for both template misses.
-/

namespace BtcLean.Impl.ISA.X86.Verify

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open Eval.Numeric (Effects)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core

set_option maxRecDepth 65536

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {bias sp low fs canary ret data stop buf fresh : Word} {s t u v : State}
  {live remaining : Word → Prop} {response : State → Option State}
  {op : UInt8} {n count : Nat} {flags : BtcLean.Script.Flags} {items : List (List UInt8)}
  {token : Script.Token} {tail : List UInt8} {ptr move a base : Word} {bytes : List UInt8}

open BtcLean.Impl.ISA.Tokenizer (word)

/-- A script that starts with a nonempty push matches neither template. -/
theorem pushHead {rest : List UInt8} {width : Nat} {obj : Word}
    (view : ScriptRange m data stop (op :: tail))
    (ptr : UserSpan p.readable obj 8) (objGap : DisjointRead sp width obj 32)
    (bytes : UserSpan p.readable data (op :: tail).length)
    (gap : DisjointRead sp width data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, rest)) (pos : 0 < token.data.length) :
    OffTemplate p m sp obj data width (op :: tail).length := by
  have bounds := Spend.pushBounds parse pos
  rw [(Script.Token.read_consumes parse).1] at bounds
  have first := view.contents 0 (by simp)
  change m (data + 0) = op.toBitVec at first
  rw [VectorFrame.addZero] at first
  have eq : (m data).toNat = op.toNat := by rw [first]; rfl
  exact ⟨ptr, objGap, bytes, gap, by omega, by omega, .inl (by omega)⟩

/-- A nonempty push at the start of a preserved script suffices
for both linked misses, independently of the remaining script. -/
theorem Suffix.pushChecksFrom {rest : List UInt8}
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (bytes : UserSpan p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, rest))
    (pos : 0 < token.data.length) (limit : (op :: tail).length ≤ 10000)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (effects : Effects live t.regs low sp (r 9) t.mem u.mem)
    (mapped : ∀ {a : Word} {code : Array (BitVec 8)}, Mapped a code t.mem →
      UserSpan p.executable a code.size → Span live a code.size → Mapped a code u.mem) :
    TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6) := by
  have transport {a : Word} {code : Array (BitVec 8)} (old : TemplateText p s.mem sp a code)
      (keep : Span live a code.size) : TemplateText p u.mem sp a code :=
    ⟨mapped (old.preserved path).1 old.2.1 keep, old.2⟩
  have text := transport h.text (h.image.mono h.subset)
  have p2sh := transport h.p2sh.1 h.p2sh.2
  have program := transport h.program.1 h.program.2
  have shapes := shapeLocations bias
  dsimp only at shapes
  rw [← shapes.1] at p2sh
  rw [← shapes.2] at program
  refine ⟨text, ctx.read, ctx.write, ctx.aligned, ?_, ?_⟩
  · intro heap rs f err frame args ptr miss
    apply callP2SHWith (text.after frame) ctx.read ctx.write p2sh.2.1 _ args ptr miss
    intro mem regs fl next top link script
    have image := (p2sh.after frame).after next
    obtain ⟨layout, view⟩ :=
      h.lockingBytes (u := u) (heap := mem) locking span gap path start effects
        (fun a k safe => (next a k safe).trans (frame a k safe))
    have obj := locking.object.1.storeField 1840 24 (by decide)
    refine p2shMissWith image.1 (image.2.2.storeField 1840 24 (by decide))
      (Spend.xSlot ctx.read (by decide)) (Spend.xSlot ctx.write (by decide)) top link
      (by rw [script]; exact locking.size) (by rw [script]; exact obj.field 28 4 (by decide))
      (by rw [script]; exact layout) limit ?_ ctx.tls
      (ctx.away.1.storeField 1840 24 (by decide)) image.2.1
    intro _ _
    rw [script]
    exact pushHead view locking.ptr obj bytes (locking.script.1.storeField 1840 24 (by decide))
      parse pos
  intro heap rs f err frame args ptr slot
  apply callWitnessWith (text.after frame) ctx.read ctx.write program.2.1 _ args ptr slot
  intro mem regs fl next top link script
  have image := (program.after frame).after next
  obtain ⟨layout, view⟩ :=
    h.lockingBytes (u := u) (heap := mem) locking span gap path start effects
      (fun a k safe => (next a k safe).trans (frame a k safe))
  have obj := locking.object.1.storeField 1792 72 (by decide)
  refine witnessMissWith image.1 (image.2.2.storeField 1792 72 (by decide))
    (Spend.xSlot ctx.read (by decide)) (Spend.xSlot ctx.write (by decide)) top link
    (by rw [script]; exact locking.size) (by rw [script]; exact obj.field 28 4 (by decide))
    (by rw [script]; exact layout) limit ?_ ctx.tls (ctx.away.1.storeField 1792 72 (by decide))
    image.2.1
  intro _ _
  rw [script]
  exact pushHead view locking.ptr obj bytes (locking.script.1.storeField 1792 72 (by decide))
    parse pos

/-- Template checks on the original locking script return false
after either the single-byte copy or the memmove path. -/
theorem Suffix.pushChecks
    (h : Suffix p live remaining s.mem bias sp low fs r flags items)
    (ctx : Context p s.mem bias sp fs (r 9) canary)
    (locking : Locking p s.mem (bias + coreAMD64EvalScriptBase) sp (r 9) fs (r 6) data stop
      (op :: tail))
    (span : Span live data (op :: tail).length)
    (gap : DisjointRead low 136 data (op :: tail).length)
    (bytes : UserSpan p.readable data (op :: tail).length)
    (parse : Script.Token.read op tail = some (token, []))
    (pos : 0 < token.data.length) (bound : token.data.length ≤ 520)
    (path : CheckedTrace p s t)
    (start : LockingCall (bias + coreAMD64VerifyScriptBase) sp fs canary r s.mem t)
    (run : Pushed p live response bias move sp low fs (r 9) buf fresh ptr token.data t u)
    (write : UserSpan p.writable (low + 16) 120) :
    TemplateReady p u.mem (bias + coreAMD64VerifyScriptBase) sp fs (r 6) := by
  have ⟨_, _, _, _, _, _, effects⟩ := run.2.2.2
  exact h.pushChecksFrom ctx locking span gap bytes parse pos (Spend.payloadLength parse bound)
    path start effects (fun image exec held => run.mapped write image exec held)

end BtcLean.Impl.ISA.X86.Verify
