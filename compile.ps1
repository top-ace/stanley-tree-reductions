# Offline release build. A populated Tectonic cache is required.
[CmdletBinding()]
param(
    [string] $CacheDir = $env:TECTONIC_CACHE_DIR,
    [string] $FontConfig = $env:FONTCONFIG_FILE
)

$ErrorActionPreference = 'Stop'
$report = Join-Path $PSScriptRoot 'build'
[void](New-Item -ItemType Directory -Path $report -Force)
$consoleFile = Join-Path $report 'tectonic.txt'
$localCache = Join-Path $report 'tex-cache'
$localFonts = Join-Path $report 'fonts.conf'
$oldCache = $env:TECTONIC_CACHE_DIR
$oldFonts = $env:FONTCONFIG_FILE
$oldDate = $env:SOURCE_DATE_EPOCH
$oldXdg = $env:XDG_CACHE_HOME
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not $PSBoundParameters.ContainsKey('CacheDir') -and (Test-Path -LiteralPath $localCache)) {
        $CacheDir = $localCache
    }
    if (-not $PSBoundParameters.ContainsKey('FontConfig') -and (Test-Path -LiteralPath $localFonts)) {
        $FontConfig = $localFonts
    }
    if ($CacheDir) { $env:TECTONIC_CACHE_DIR = (Resolve-Path -LiteralPath $CacheDir).Path }
    if ($FontConfig) { $env:FONTCONFIG_FILE = (Resolve-Path -LiteralPath $FontConfig).Path }
    $env:XDG_CACHE_HOME = Join-Path $report 'fontcache'
    $env:SOURCE_DATE_EPOCH = '1798243200'
    tectonic --only-cached --untrusted --keep-logs --color never main.tex *> $consoleFile
    $exitStatus = $LASTEXITCODE
    $console = Get-Content -LiteralPath $consoleFile -Raw
    Write-Output $console
    if ($exitStatus -ne 0 -or $console -match '(?im)^\s*(?:warning|error|fatal):') {
        throw 'Tectonic failed or issued a diagnostic.'
    }
    $log = Get-Content -LiteralPath 'main.log' -Raw
    $problem = '(?im)^!|(?:LaTeX(?: Font)?|Package [\w-]+|Class [\w-]+) (?:Warning|Error)|Overfull|Underfull|Missing character|undefined (?:references?|citations?)|multiply defined|Rerun to get'
    if ($log -match $problem) { throw "TeX log diagnostic $($Matches[0])" }
    if ((Get-Item -LiteralPath 'main.pdf').Length -lt 1) { throw 'No PDF content.' }
    Get-FileHash -Algorithm SHA256 -LiteralPath 'main.pdf' | Select-Object -ExpandProperty Hash
} finally {
    $env:TECTONIC_CACHE_DIR = $oldCache
    $env:FONTCONFIG_FILE = $oldFonts
    $env:SOURCE_DATE_EPOCH = $oldDate
    $env:XDG_CACHE_HOME = $oldXdg
    Pop-Location
}
