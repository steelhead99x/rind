// Ship the font's copyright and license with the self-hosted files.
import license from "@fontsource-variable/geist/LICENSE?raw";
import type { APIRoute } from "astro";

export const GET: APIRoute = () => new Response(license);
